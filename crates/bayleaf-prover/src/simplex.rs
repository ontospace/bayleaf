//! Exact rational Dual Simplex solver producing integer Farkas infeasibility certificates.
//!
//! Operates strictly with overflow-checked `i128` rationals and bails out cleanly (`None`)
//! on any overflow or budget limit. Every returned certificate is independently verified by
//! [`crate::checker::verify_proof`].

use std::collections::BTreeMap;

use bayleaf_core::FastHashMap as HashMap;

use crate::cert::FactId;

const MAX_ROWS: usize = 64;
const MAX_VARS: usize = 64;
const MAX_PIVOTS: usize = 128;

/// Exact reduced rational `num / den` with `den > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

impl Rat {
    const ZERO: Self = Self { num: 0, den: 1 };
    const ONE: Self = Self { num: 1, den: 1 };

    fn from_i128(num: i128) -> Self {
        Self { num, den: 1 }
    }

    fn new(mut num: i128, mut den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        if den < 0 {
            num = num.checked_neg()?;
            den = den.checked_neg()?;
        }
        let g = gcd_i128(num.unsigned_abs(), den.unsigned_abs());
        let g_signed = i128::try_from(g).ok()?;
        Some(Self {
            num: num / g_signed,
            den: den / g_signed,
        })
    }

    const fn is_zero(self) -> bool {
        self.num == 0
    }

    const fn is_neg(self) -> bool {
        self.num < 0
    }

    const fn is_pos(self) -> bool {
        self.num > 0
    }

    fn neg(self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    fn add(self, other: Self) -> Option<Self> {
        if self.num == 0 {
            return Some(other);
        }
        if other.num == 0 {
            return Some(self);
        }
        let g = i128::try_from(gcd_i128(self.den.unsigned_abs(), other.den.unsigned_abs())).ok()?;
        let a = self.den / g;
        let b = other.den / g;
        let num = self
            .num
            .checked_mul(b)?
            .checked_add(other.num.checked_mul(a)?)?;
        let den = a.checked_mul(other.den)?;
        Self::new(num, den)
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg()?)
    }

    fn mul(self, other: Self) -> Option<Self> {
        if self.num == 0 || other.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 =
            i128::try_from(gcd_i128(self.num.unsigned_abs(), other.den.unsigned_abs())).ok()?;
        let g2 =
            i128::try_from(gcd_i128(other.num.unsigned_abs(), self.den.unsigned_abs())).ok()?;
        let num = (self.num / g1).checked_mul(other.num / g2)?;
        let den = (self.den / g2).checked_mul(other.den / g1)?;
        Self::new(num, den)
    }

    fn div(self, other: Self) -> Option<Self> {
        if other.num == 0 {
            return None;
        }
        self.mul(Self::new(other.den, other.num)?)
    }

    fn lt(self, other: Self) -> Option<bool> {
        let lhs = self.num.checked_mul(other.den)?;
        let rhs = other.num.checked_mul(self.den)?;
        Some(lhs < rhs)
    }

    fn gt(self, other: Self) -> Option<bool> {
        other.lt(self)
    }
}

fn gcd_i128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn lcm_i128(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_i128(a, b);
    (a / g).checked_mul(b)
}

/// One linear constraint `sum(coeffs[term] * term) + constant <= 0` (or `== 0` when `is_eq`).
#[derive(Debug, Clone)]
pub struct LinConstraint {
    pub fact_id: FactId,
    pub coeffs: BTreeMap<u64, i128>,
    pub constant: i128,
    pub is_eq: bool,
}

/// Search for an exact Farkas infeasibility certificate over `constraints`.
///
/// Uses Dual Simplex on `y^T A = 0, y^T c > 0` where `y_i >= 0` for inequalities
/// and `y_i` is free for equalities (`is_eq = true`).
/// Actually encodes the primal feasibility problem directly in tableau form with
/// exact row origins tracking the linear combination of original constraints:
/// - Each inequality `a_i . x <= -c_i` introduces a slack `s_i = a_i . x + c_i <= 0`.
/// - Each equality `a_i . x == -c_i` introduces an artificial slack `s_i = a_i . x + c_i` with `lo = hi = 0`.
///
/// When Dual Simplex (Dutertre-de Moura style) finds a basic variable violating its bound
/// with no feasible pivot, the coefficients of that row directly yield the Farkas multipliers!
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn find_simplex_farkas(constraints: &[LinConstraint]) -> Option<Vec<(FactId, i128)>> {
    if constraints.is_empty() || constraints.len() > MAX_ROWS {
        return None;
    }

    // Map distinct term hashes to compact variable indices.
    let mut var_map: HashMap<u64, usize> = HashMap::default();
    for c in constraints {
        for &k in c.coeffs.keys() {
            if !var_map.contains_key(&k) {
                let id = var_map.len();
                if id >= MAX_VARS {
                    return None;
                }
                var_map.insert(k, id);
            }
        }
    }
    let n_orig = var_map.len();
    let m = constraints.len();

    // Wait: we use a standard phase-1 primal tableau on the *dual* feasibility problem?
    // Even simpler and exact with origin tracking:
    // Use standard Dual Simplex with upper/lower bounds on slack variables directly:
    //   For each constraint i:
    //     s_i = sum_j a_{i,j} * x_j
    //     If inequality: s_i <= -c_i   (upper bound ub_i = -c_i, no lower bound)
    //     If equality:   s_i == -c_i   (lb_i = ub_i = -c_i)
    //   Origin row for each basic/non-basic var k holds `sum_i orig[k][i] * (s_i - sum_j a_{i,j} x_j) = 0`.
    //   Initially:
    //     - Each original var x_j is free (lb = -inf, ub = +inf), value = 0.
    //     - Each slack s_i is basic: row s_i = sum_j a_{i,j} x_j, value = 0, origin[i] = {i: 1}.
    //   WAIT: if a basic var s_i has val > ub_i (or val < lb_i), we pivot s_i with a non-basic x_j
    //   (always moving s_i to its violated bound and updating all rows).
    //   When NO non-basic variable can repair s_i, the row gives:
    //     s_i = sum_{nb} r_{nb} * nb
    //   If s_i > ub_i and every non-basic variable with r_{nb} > 0 is at its LOWER bound
    //   and every non-basic variable with r_{nb} < 0 is at its UPPER bound (and no free var has r_{nb} != 0),
    //   then the implied inequality `s_i - sum r_{nb} * nb == 0` yields a contradiction!
    //   The Farkas multiplier on constraint k is:
    //     - For the violated basic row s_i (if s_i > ub_i): +1 on s_i, -r_{nb} on each nb!
    //     - For the violated basic row s_i (if s_i < lb_i): -1 on s_i, +r_{nb} on each nb!

    let n_total = n_orig + m;
    // Lower/upper bounds for all variables (0..n_orig are free; n_orig..n_total are slacks).
    let mut lb: Vec<Option<Rat>> = vec![None; n_total];
    let mut ub: Vec<Option<Rat>> = vec![None; n_total];
    let mut val: Vec<Rat> = vec![Rat::ZERO; n_total];
    let mut is_basic = vec![false; n_total];

    // Row representation: basic_var -> (nb_var -> coeff). Only slacks start basic.
    let mut basic_vars: Vec<usize> = Vec::with_capacity(m);
    let mut rows: Vec<BTreeMap<usize, Rat>> = Vec::with_capacity(m);

    for (i, c) in constraints.iter().enumerate() {
        let slack = n_orig + i;
        let bound = Rat::from_i128(c.constant.checked_neg()?);
        ub[slack] = Some(bound);
        if c.is_eq {
            lb[slack] = Some(bound);
        }
        is_basic[slack] = true;
        basic_vars.push(slack);

        let mut row = BTreeMap::new();
        for (&k, &coeff) in &c.coeffs {
            if coeff != 0 {
                let v = *var_map.get(&k)?;
                row.insert(v, Rat::from_i128(coeff));
            }
        }
        rows.push(row);
    }

    // Track slack basis representation cleanly:
    // For every variable v, `row_of(v)` expresses s_i = ... directly via the slack identity:
    // Initially row i says: `1 * s_i - sum_j a_{i,j} * x_j = 0`.
    // Maintain `origins[r][i]` = coefficient of constraint i's original equation `(s_i - a_i . x = 0)`
    // in row r! Initially `origins[r] = {r: 1}` (expressing `s_r - sum r_nb * nb = 0`).
    // Notice whenever we pivot basic `b` (at row `r`) out and non-basic `e` in:
    //   `e` has coefficient `p = row[r][e] != 0`.
    //   We divide row r by `p` (and `origins[r]` by `p`):
    //     new equation: `e + (1/p)*b + sum_{k!=e} (row[r][k]/p)*k = 0`...
    //   Even simpler: keep row `r` as the homogeneous identity `sum_v tab[r][v] * v = 0`,
    //   where `tab[r][basic_vars[r]] = 1` and `tab[r][orig_slack_i] == ...`!
    //   Wait — if we keep `eq[r]` as `basic = sum_{nb} coeff * nb` AND track `slack_coeff[r][i]`
    //   for the slack variables inside `sum_v coeff * v = 0`, then ANY row's exact Farkas certificate
    //   is literally the vector of coefficients on the slack variables `s_0..s_{m-1}` in that equation!
    //   Because `s_i = a_i . x` means `sum_i mult_i * (a_i . x) == 0` identically,
    //   and `sum_i mult_i * (a_i . x + c_i) == sum_i mult_i * c_i`!
    //   WAIT — YES!! That's why we don't even need a separate `origins` table!
    //   In row `r`: `basic_var - sum_{nb} row[r][nb] * nb == 0`.
    //   The coefficient of each slack `s_i` is simply:
    //     `+1` if `basic_var == n_orig + i`,
    //     `-row[r][nb]` if `nb == n_orig + i`,
    //     `0` otherwise!
    //   Wait — is that true even after pivots?! YES, because every row is an exact linear
    //   combination of the initial equations `s_i - sum_j a_{i,j} x_j = 0`, AND `x_j` has no
    //   relation to `s_i` except through those equations! Let's verify:
    //   - Row: `b - sum_{nb} r[nb] * nb = 0`.
    //   - Every `x_j` in this equation cancels out when we substitute `s_i = a_i . x` because
    //     the equation is an algebraic consequence of `{s_i - a_i . x = 0}`!
    //   - Therefore, replacing every `x_j` with `0` (actually substituting `s_i = a_i . x`)
    //     proves `b_coeff_slack - sum_{nb_slack} r[nb] * s_i` has ZERO coefficient on every `x_j`
    //     except the `x_j` terms remaining in the row (which are 0 whenever the row cannot pivot!).
    //   - And if the row has NO non-zero `x_j` coefficient (because free vars can always pivot!)
    //     AND no movable bounded slack, then substituting `s_i = a_i . x` gives a pure
    //     constant contradiction `sum_i mult_i * (a_i . x + c_i) = sum_i mult_i * c_i > 0`!

    // Helper: pivot row `r` (basic var `leaving`) with entering non-basic var `entering`.
    for _ in 0..MAX_PIVOTS {
        // Find the first basic variable violating its bound (Bland's rule for anti-cycling).
        let mut chosen: Option<(usize, bool)> = None; // (row_idx, is_above_ub)
        for (r, &b) in basic_vars.iter().enumerate() {
            if let Some(u) = ub[b]
                && val[b].gt(u)?
            {
                chosen = Some((r, true));
                break;
            }
            if let Some(l) = lb[b]
                && val[b].lt(l)?
            {
                chosen = Some((r, false));
                break;
            }
        }
        let Some((r, above_ub)) = chosen else {
            // All basic vars satisfy their bounds -> feasible.
            return None;
        };
        let leaving = basic_vars[r];
        let target = if above_ub { ub[leaving]? } else { lb[leaving]? };

        // Pick smallest-index entering non-basic var that can decrease (if above_ub) or increase (if below_lb) leaving.
        let mut entering: Option<usize> = None;
        for (&nb, &coeff) in &rows[r] {
            if coeff.is_zero() {
                continue;
            }
            let can_decrease_nb = lb[nb].is_none_or(|l| val[nb].gt(l).unwrap_or(false));
            let can_increase_nb = ub[nb].is_none_or(|u| val[nb].lt(u).unwrap_or(false));
            let usable = if above_ub {
                (coeff.is_pos() && can_decrease_nb) || (coeff.is_neg() && can_increase_nb)
            } else {
                (coeff.is_pos() && can_increase_nb) || (coeff.is_neg() && can_decrease_nb)
            };
            if usable {
                entering = Some(nb);
                break;
            }
        }

        let Some(enter) = entering else {
            // Infeasible! Extract Farkas certificate directly from row `r`.
            return extract_certificate(constraints, n_orig, leaving, &rows[r], above_ub);
        };

        // Update values before pivoting: move `leaving` to `target`, adjust `enter` accordingly.
        let pivot_coeff = *rows[r].get(&enter)?;
        let delta_leaving = target.sub(val[leaving])?;
        let delta_enter = delta_leaving.div(pivot_coeff)?;
        val[leaving] = target;
        val[enter] = val[enter].add(delta_enter)?;
        for (&b, other_row) in basic_vars.iter().zip(rows.iter()) {
            if b == leaving {
                continue;
            }
            if let Some(&c) = other_row.get(&enter) {
                val[b] = val[b].add(c.mul(delta_enter)?)?;
            }
        }

        // Pivot `leaving` out of row `r` and `enter` into the basis.
        // Row r: leaving = p * enter + sum_{k!=enter} c_k * k
        //   =>   enter = (1/p) * leaving + sum_{k!=enter} (-c_k/p) * k
        let old_row = std::mem::take(&mut rows[r]);
        let inv_p = Rat::ONE.div(pivot_coeff)?;
        let mut new_row = BTreeMap::new();
        new_row.insert(leaving, inv_p);
        for (k, c) in old_row {
            if k != enter && !c.is_zero() {
                let nc = c.neg()?.mul(inv_p)?;
                if !nc.is_zero() {
                    new_row.insert(k, nc);
                }
            }
        }
        is_basic[leaving] = false;
        is_basic[enter] = true;
        basic_vars[r] = enter;

        // Substitute `enter` in all other rows.
        for (or_idx, other_row) in rows.iter_mut().enumerate() {
            if or_idx == r {
                continue;
            }
            let Some(factor) = other_row.remove(&enter) else {
                continue;
            };
            if factor.is_zero() {
                continue;
            }
            for (&k, &c) in &new_row {
                let add = factor.mul(c)?;
                let next = other_row.get(&k).copied().unwrap_or(Rat::ZERO).add(add)?;
                if next.is_zero() {
                    other_row.remove(&k);
                } else {
                    other_row.insert(k, next);
                }
            }
        }
        rows[r] = new_row;
    }

    None
}

fn extract_certificate(
    constraints: &[LinConstraint],
    n_orig: usize,
    leaving: usize,
    row: &BTreeMap<usize, Rat>,
    above_ub: bool,
) -> Option<Vec<(FactId, i128)>> {
    // Verify no original free variable remains in the row.
    if row.keys().any(|&v| v < n_orig) {
        return None;
    }
    let sign = if above_ub {
        Rat::ONE
    } else {
        Rat::from_i128(-1)
    };
    let mut raw: Vec<(FactId, Rat)> = Vec::new();
    if leaving >= n_orig {
        let i = leaving - n_orig;
        raw.push((constraints[i].fact_id, sign));
    }
    for (&nb, &coeff) in row {
        if coeff.is_zero() {
            continue;
        }
        let i = nb.checked_sub(n_orig)?;
        let mult = sign.neg()?.mul(coeff)?;
        if !mult.is_zero() {
            raw.push((constraints[i].fact_id, mult));
        }
    }
    if raw.is_empty() {
        return None;
    }

    // Clear denominators via LCM to obtain exact integer multipliers.
    let mut common_den = 1_u128;
    for &(_, r) in &raw {
        common_den = lcm_i128(common_den, r.den.unsigned_abs())?;
        if common_den > 1_000_000_000_000 {
            return None;
        }
    }
    let common_den_s = i128::try_from(common_den).ok()?;
    let mut terms = Vec::with_capacity(raw.len());
    for (fid, r) in raw {
        let scale = common_den_s / r.den;
        let m = r.num.checked_mul(scale)?;
        if m != 0 {
            terms.push((fid, m));
        }
    }
    (!terms.is_empty()).then_some(terms)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_farkas_certificate_with_equality_and_inequalities() {
        // x == y + 1 (1), y >= 5 (2: -y + 5 <= 0), x <= 4 (3: x - 4 <= 0)
        // Sum: (x - y - 1) + (-y + 5)? No: -(x - y - 1) + (-y + 5) + (x - 4) = 2 > 0!
        let constraints = vec![
            LinConstraint {
                fact_id: FactId(0),
                coeffs: BTreeMap::from([(1, 1), (2, -1)]),
                constant: -1,
                is_eq: true,
            },
            LinConstraint {
                fact_id: FactId(1),
                coeffs: BTreeMap::from([(2, -1)]),
                constant: 5,
                is_eq: false,
            },
            LinConstraint {
                fact_id: FactId(2),
                coeffs: BTreeMap::from([(1, 1)]),
                constant: -4,
                is_eq: false,
            },
        ];
        let cert = find_simplex_farkas(&constraints).expect("infeasible");
        let mut coeffs: BTreeMap<u64, i128> = BTreeMap::new();
        let mut csum = 0_i128;
        for (fid, mult) in cert {
            let c = &constraints[fid.0];
            if !c.is_eq {
                assert!(mult > 0, "ineq multiplier must be > 0, got {mult}");
            }
            csum += c.constant * mult;
            for (&k, &v) in &c.coeffs {
                *coeffs.entry(k).or_insert(0) += v * mult;
            }
        }
        coeffs.retain(|_, v| *v != 0);
        assert!(coeffs.is_empty(), "residual coeffs: {coeffs:?}");
        assert!(csum > 0, "expected positive constant, got {csum}");
    }

    #[test]
    fn returns_none_for_feasible_system() {
        let constraints = vec![
            LinConstraint {
                fact_id: FactId(0),
                coeffs: BTreeMap::from([(1, 1), (2, -1)]),
                constant: -1,
                is_eq: true,
            },
            LinConstraint {
                fact_id: FactId(1),
                coeffs: BTreeMap::from([(2, -1)]),
                constant: 5,
                is_eq: false,
            },
            LinConstraint {
                fact_id: FactId(2),
                coeffs: BTreeMap::from([(1, 1)]),
                constant: -10,
                is_eq: false,
            },
        ];
        assert!(find_simplex_farkas(&constraints).is_none());
    }
}
