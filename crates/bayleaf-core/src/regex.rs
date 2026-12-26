//! A small matcher for the regular expressions of `--methods-to-test`.

/// The number of steps after which a match counts as failed.
const MAX_STEPS: usize = 1_000_000;

/// A compiled regular expression with the common syntax of .NET: literals, `.`, classes, groups,
/// alternatives, anchors and quantifiers.
#[derive(Debug, Clone)]
pub struct Regex {
    root: Node,
}

#[derive(Debug, Clone)]
enum Node {
    /// Alternatives, each a sequence.
    Group(Vec<Vec<Self>>),
    Repeat {
        node: Box<Self>,
        min: usize,
        max: usize,
        is_lazy: bool,
    },
    Class {
        is_negated: bool,
        items: Vec<Item>,
    },
    Start,
    End,
    /// `\b`, or `\B` with `false`.
    Boundary(bool),
}

#[derive(Debug, Clone, Copy)]
enum Item {
    Range(char, char),
    Digit(bool),
    Word(bool),
    Space(bool),
}

impl Item {
    fn matches(self, c: char) -> bool {
        match self {
            Self::Range(from, to) => from <= c && c <= to,
            Self::Digit(expected) => c.is_numeric() == expected,
            Self::Word(expected) => is_word(c) == expected,
            Self::Space(expected) => c.is_whitespace() == expected,
        }
    }
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

impl Regex {
    /// Compiles `pattern`.
    ///
    /// # Errors
    /// Returns a message if the pattern is not valid or uses a rare feature.
    pub fn new(pattern: &str) -> Result<Self, String> {
        let chars: Vec<char> = pattern.chars().collect();
        let mut parser = Parser {
            chars: &chars,
            pos: 0,
            depth: 0,
        };
        let root = parser.alternatives();
        match root {
            Ok(root) if parser.pos == chars.len() => Ok(Self { root }),
            Ok(_) => Err(format!("Invalid pattern '{pattern}': Too many )'s.")),
            Err(message) => Err(format!("Invalid pattern '{pattern}': {message}")),
        }
    }

    /// Whether some part of `text` matches.
    #[must_use]
    pub fn is_match(&self, text: &str) -> bool {
        let text: Vec<char> = text.chars().collect();
        let mut matcher = Matcher {
            text: &text,
            steps: 0,
        };
        (0..=text.len()).any(|start| matcher.node(&self.root, start, &mut |_, _| true))
    }
}

struct Parser<'a> {
    chars: &'a [char],
    pos: usize,
    depth: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += 1;
        Some(c)
    }

    fn eat(&mut self, c: char) -> bool {
        let is_next = self.peek() == Some(c);
        self.pos += usize::from(is_next);
        is_next
    }

    fn alternatives(&mut self) -> Result<Node, String> {
        self.depth += 1;
        if self.depth > 100 {
            return Err("Too many groups.".to_owned());
        }
        let mut alternatives = vec![Vec::new()];
        while let Some(c) = self.peek() {
            if c == ')' {
                break;
            }
            if self.eat('|') {
                alternatives.push(Vec::new());
                continue;
            }
            let atom = self.atom()?;
            let node = self.quantifiers(atom)?;
            if let Some(sequence) = alternatives.last_mut() {
                sequence.push(node);
            }
        }
        self.depth -= 1;
        Ok(Node::Group(alternatives))
    }

    fn atom(&mut self) -> Result<Node, String> {
        let is_negated = false;
        let literal = |c| Node::Class {
            is_negated,
            items: vec![Item::Range(c, c)],
        };
        Ok(match self.next().unwrap_or_default() {
            '(' => {
                if self.eat('?') && !self.eat(':') {
                    return Err("Unsupported grouping construct.".to_owned());
                }
                let group = self.alternatives()?;
                if !self.eat(')') {
                    return Err("Not enough )'s.".to_owned());
                }
                group
            }
            '[' => self.class()?,
            '.' => Node::Class {
                is_negated: true,
                items: vec![Item::Range('\n', '\n')],
            },
            '^' => Node::Start,
            '$' => Node::End,
            '\\' => match self.next() {
                Some('b') => Node::Boundary(true),
                Some('B') => Node::Boundary(false),
                Some(c) => Node::Class {
                    is_negated,
                    items: vec![escape(c)?],
                },
                None => return Err("Illegal \\ at end of pattern.".to_owned()),
            },
            '*' | '+' | '?' => {
                return Err("Quantifier following nothing.".to_owned());
            }
            c => literal(c),
        })
    }

    fn class(&mut self) -> Result<Node, String> {
        let is_negated = self.eat('^');
        let mut items = Vec::new();
        loop {
            let c = self.next().ok_or("Unterminated [] set.")?;
            if c == ']' && !items.is_empty() {
                return Ok(Node::Class { is_negated, items });
            }
            let item = self.class_item(c)?;
            let is_range = self.peek() == Some('-')
                && self
                    .chars
                    .get(self.pos + 1)
                    .is_some_and(|next| *next != ']');
            if let (Item::Range(from, _), true) = (item, is_range) {
                self.pos += 1;
                let end = self.next().ok_or("Unterminated [] set.")?;
                let Item::Range(_, to) = self.class_item(end)? else {
                    return Err("Cannot include a class in a character range.".to_owned());
                };
                if from > to {
                    return Err("[x-y] range in reverse order.".to_owned());
                }
                items.push(Item::Range(from, to));
            } else {
                items.push(item);
            }
        }
    }

    fn class_item(&mut self, c: char) -> Result<Item, String> {
        if c == '\\' {
            return escape(self.next().ok_or("Unterminated [] set.")?);
        }
        Ok(Item::Range(c, c))
    }

    fn quantifiers(&mut self, node: Node) -> Result<Node, String> {
        let (min, max) = match self.peek() {
            Some('*') => (0, usize::MAX),
            Some('+') => (1, usize::MAX),
            Some('?') => (0, 1),
            Some('{') => match self.bounds() {
                Some((min, max)) if min <= max => (min, max),
                Some(_) => return Err("Illegal {x,y} with x > y.".to_owned()),
                None => return Ok(node),
            },
            _ => return Ok(node),
        };
        self.pos += 1;
        let is_lazy = self.eat('?');
        if matches!(self.peek(), Some('*' | '+' | '?')) {
            return Err("Nested quantifier.".to_owned());
        }
        Ok(Node::Repeat {
            node: Box::new(node),
            min,
            max,
            is_lazy,
        })
    }

    /// `{n}`, `{n,}` or `{n,m}`, up to the closing brace. Other text is not a quantifier.
    fn bounds(&mut self) -> Option<(usize, usize)> {
        let rest = self.chars.get(self.pos + 1..)?;
        let len = rest.iter().position(|c| *c == '}')?;
        let text: String = rest.get(..len)?.iter().collect();
        let bounds = match text.split_once(',') {
            None => {
                let count = text.parse().ok()?;
                (count, count)
            }
            Some((min, "")) => (min.parse().ok()?, usize::MAX),
            Some((min, max)) => (min.parse().ok()?, max.parse().ok()?),
        };
        self.pos += len + 1;
        Some(bounds)
    }
}

fn escape(c: char) -> Result<Item, String> {
    Ok(match c {
        'd' => Item::Digit(true),
        'D' => Item::Digit(false),
        'w' => Item::Word(true),
        'W' => Item::Word(false),
        's' => Item::Space(true),
        'S' => Item::Space(false),
        't' => Item::Range('\t', '\t'),
        'n' => Item::Range('\n', '\n'),
        'r' => Item::Range('\r', '\r'),
        c if c.is_alphanumeric() => return Err(format!("Unrecognized escape sequence \\{c}.")),
        c => Item::Range(c, c),
    })
}

struct Matcher<'a> {
    text: &'a [char],
    steps: usize,
}

/// What must match after a node.
type Next<'n, 'a> = &'n mut dyn FnMut(&mut Matcher<'a>, usize) -> bool;

impl<'a> Matcher<'a> {
    fn node(&mut self, node: &Node, at: usize, next: Next<'_, 'a>) -> bool {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return false;
        }
        let is_word_at =
            |at: Option<usize>| (at.and_then(|at| self.text.get(at))).is_some_and(|c| is_word(*c));
        match node {
            Node::Group(alternatives) => {
                (alternatives.iter()).any(|sequence| self.sequence(sequence, at, next))
            }
            Node::Repeat {
                node,
                min,
                max,
                is_lazy,
            } => self.repeat(node, (*min, *max, *is_lazy), at, next),
            Node::Class { is_negated, items } => {
                let is_match = (self.text.get(at))
                    .is_some_and(|c| items.iter().any(|item| item.matches(*c)) != *is_negated);
                is_match && next(self, at + 1)
            }
            Node::Start => at == 0 && next(self, at),
            Node::End => {
                let is_end = at == self.text.len()
                    || at + 1 == self.text.len() && self.text.get(at) == Some(&'\n');
                is_end && next(self, at)
            }
            Node::Boundary(expected) => {
                let is_boundary = is_word_at(at.checked_sub(1)) != is_word_at(Some(at));
                is_boundary == *expected && next(self, at)
            }
        }
    }

    fn sequence(&mut self, nodes: &[Node], at: usize, next: Next<'_, 'a>) -> bool {
        match nodes {
            [] => next(self, at),
            [first, rest @ ..] => self.node(first, at, &mut |matcher, at| {
                matcher.sequence(rest, at, next)
            }),
        }
    }

    fn repeat(
        &mut self,
        node: &Node,
        (min, max, is_lazy): (usize, usize, bool),
        at: usize,
        next: Next<'_, 'a>,
    ) -> bool {
        if min == 0 && is_lazy && next(self, at) {
            return true;
        }
        let bounds = (min.saturating_sub(1), max.saturating_sub(1), is_lazy);
        let is_repeated = max > 0
            && self.node(node, at, &mut |matcher, end| {
                // A repetition without text cannot go on forever.
                (end > at || min > 0) && matcher.repeat(node, bounds, end, next)
            });
        is_repeated || min == 0 && !is_lazy && next(self, at)
    }
}

#[cfg(test)]
mod tests {
    use super::Regex;

    #[test]
    fn matches_the_common_syntax() {
        let cases = [
            ("", "a", true),
            ("Beta", "Mod.K.Beta1", true),
            ("^Beta", "Mod.K.Beta1", false),
            ("^Mod\\..*Beta\\d$", "Mod.K.Beta1", true),
            ("[A-B][a-z]+\\d$", "Beta2", true),
            ("Alpha|Gam", "x.Gam_x", true),
            ("(Al|Ga)[^m]", "Gam", false),
            ("a{2,3}b", "xaab", true),
            ("^a{2,3}$", "aaaa", false),
            ("^(?:ab)*?c", "ababc", true),
            ("^(a*)*$", "aaaaaaaaaaaaaaaaab", false),
            ("G\\b", "In.G", true),
            ("[]a]", "]", true),
            ("BETA", "Beta", false),
        ];
        for (pattern, text, expected) in cases {
            let regex = Regex::new(pattern).expect(pattern);
            assert_eq!(regex.is_match(text), expected, "{pattern} in {text}");
        }
        for pattern in ["(", ")", "*", "[a", "a**", "\\", "[b-a]"] {
            assert!(Regex::new(pattern).is_err(), "{pattern}");
        }
    }
}
