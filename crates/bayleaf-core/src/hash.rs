use std::fmt::Write as _;

const K: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

const INITIAL_STATE: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// Compute a 256-bit SHA-256 digest of `data`.
#[must_use]
pub fn hash_bytes(data: &[u8]) -> [u8; 32] {
    let mut state = INITIAL_STATE;
    let bit_len = (data.len() as u64).wrapping_mul(8);

    let (blocks, rem) = data.as_chunks::<64>();
    for block in blocks {
        compress_block(&mut state, block);
    }

    let mut tail = [0_u8; 128];
    let tail_len = if rem.len() + 9 <= 64 { 64 } else { 128 };
    if let Some(dest) = tail.get_mut(..rem.len()) {
        dest.copy_from_slice(rem);
    }
    if let Some(marker) = tail.get_mut(rem.len()) {
        *marker = 0x80;
    }
    if let Some(len_dest) = tail.get_mut(tail_len - 8..tail_len) {
        len_dest.copy_from_slice(&bit_len.to_be_bytes());
    }
    if let Some(tail_blocks) = tail.get(..tail_len) {
        let (final_blocks, _) = tail_blocks.as_chunks::<64>();
        for block in final_blocks {
            compress_block(&mut state, block);
        }
    }

    let mut out = [0_u8; 32];
    for (idx, word) in state.iter().enumerate() {
        let bytes = word.to_be_bytes();
        let start = idx * 4;
        if let Some(dest) = out.get_mut(start..start + 4) {
            dest.copy_from_slice(&bytes);
        }
    }
    out
}

fn compress_block(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut schedule = [0_u32; 64];
    let (words, _) = block.as_chunks::<4>();
    for (idx, word) in words.iter().take(16).enumerate() {
        schedule[idx] = u32::from_be_bytes(*word);
    }
    for idx in 16..64 {
        let s0 = schedule[idx - 15].rotate_right(7)
            ^ schedule[idx - 15].rotate_right(18)
            ^ (schedule[idx - 15] >> 3);
        let s1 = schedule[idx - 2].rotate_right(17)
            ^ schedule[idx - 2].rotate_right(19)
            ^ (schedule[idx - 2] >> 10);
        schedule[idx] = schedule[idx - 16]
            .wrapping_add(s0)
            .wrapping_add(schedule[idx - 7])
            .wrapping_add(s1);
    }

    let [
        mut va,
        mut vb,
        mut vc,
        mut vd,
        mut ve,
        mut vf,
        mut vg,
        mut vh,
    ] = *state;
    for idx in 0..64 {
        let s1 = ve.rotate_right(6) ^ ve.rotate_right(11) ^ ve.rotate_right(25);
        let ch = (ve & vf) ^ ((!ve) & vg);
        let temp1 = vh
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[idx])
            .wrapping_add(schedule[idx]);
        let s0 = va.rotate_right(2) ^ va.rotate_right(13) ^ va.rotate_right(22);
        let maj = (va & vb) ^ (va & vc) ^ (vb & vc);
        let temp2 = s0.wrapping_add(maj);

        vh = vg;
        vg = vf;
        vf = ve;
        ve = vd.wrapping_add(temp1);
        vd = vc;
        vc = vb;
        vb = va;
        va = temp1.wrapping_add(temp2);
    }

    state[0] = state[0].wrapping_add(va);
    state[1] = state[1].wrapping_add(vb);
    state[2] = state[2].wrapping_add(vc);
    state[3] = state[3].wrapping_add(vd);
    state[4] = state[4].wrapping_add(ve);
    state[5] = state[5].wrapping_add(vf);
    state[6] = state[6].wrapping_add(vg);
    state[7] = state[7].wrapping_add(vh);
}

/// Incremental SHA-256 hasher that avoids materializing large byte buffers.
#[derive(Debug, Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: INITIAL_STATE,
            buf: [0_u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            if let Some(dest) = self.buf.get_mut(self.buf_len..self.buf_len + take)
                && let Some(src) = data.get(..take)
            {
                dest.copy_from_slice(src);
            }
            self.buf_len += take;
            data = data.get(take..).unwrap_or(&[]);
            if self.buf_len == 64 {
                compress_block(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
        }
        let (blocks, rem) = data.as_chunks::<64>();
        for block in blocks {
            compress_block(&mut self.state, block);
        }
        if !rem.is_empty() {
            if let Some(dest) = self.buf.get_mut(..rem.len()) {
                dest.copy_from_slice(rem);
            }
            self.buf_len = rem.len();
        }
    }

    pub fn update_u8(&mut self, v: u8) {
        self.update(&[v]);
    }

    pub fn update_bool(&mut self, v: bool) {
        self.update_u8(u8::from(v));
    }

    pub fn update_u32(&mut self, v: u32) {
        self.update(&v.to_le_bytes());
    }

    pub fn update_u64(&mut self, v: u64) {
        self.update(&v.to_le_bytes());
    }

    pub fn update_usize(&mut self, v: usize) {
        self.update_u64(v as u64);
    }

    pub fn update_str(&mut self, s: &str) {
        self.update_usize(s.len());
        self.update(s.as_bytes());
    }

    #[must_use]
    pub fn finish(mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        let mut tail = [0_u8; 128];
        let rem_len = self.buf_len;
        let tail_len = if rem_len + 9 <= 64 { 64 } else { 128 };
        if let Some(dest) = tail.get_mut(..rem_len)
            && let Some(src) = self.buf.get(..rem_len)
        {
            dest.copy_from_slice(src);
        }
        if let Some(marker) = tail.get_mut(rem_len) {
            *marker = 0x80;
        }
        if let Some(len_dest) = tail.get_mut(tail_len - 8..tail_len) {
            len_dest.copy_from_slice(&bit_len.to_be_bytes());
        }
        if let Some(tail_blocks) = tail.get(..tail_len) {
            let (final_blocks, _) = tail_blocks.as_chunks::<64>();
            for block in final_blocks {
                compress_block(&mut self.state, block);
            }
        }
        let mut out = [0_u8; 32];
        for (idx, word) in self.state.iter().enumerate() {
            let bytes = word.to_be_bytes();
            let start = idx * 4;
            if let Some(dest) = out.get_mut(start..start + 4) {
                dest.copy_from_slice(&bytes);
            }
        }
        out
    }

    #[must_use]
    pub fn finish_hex(self) -> String {
        let digest = self.finish();
        bytes_to_hex(&digest)
    }
}

/// Format a 256-bit digest as lowercase hexadecimal.
#[must_use]
pub fn bytes_to_hex(digest: &[u8; 32]) -> String {
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(hex, "{b:02x}");
    }
    hex
}

/// Compute lowercase hex SHA-256 digest of `data`.
#[must_use]
pub fn hash_hex(data: &[u8]) -> String {
    bytes_to_hex(&hash_bytes(data))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_empty_and_abc() {
        assert_eq!(
            hash_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hash_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn streaming_sha256_matches_one_shot_across_boundaries() {
        let sizes = [0_usize, 1, 3, 55, 56, 63, 64, 65, 119, 120, 128, 257, 1024];
        for n in sizes {
            let data: Vec<u8> = (0..n)
                .map(|i| u8::try_from((i * 37 + 11) % 256).unwrap_or(0))
                .collect();
            let expected = hash_hex(&data);
            for chunk in [1_usize, 7, 32, 64, 100] {
                let mut h = Sha256::new();
                for slice in data.chunks(chunk) {
                    h.update(slice);
                }
                assert_eq!(h.finish_hex(), expected, "n={n}, chunk={chunk}");
            }
        }
    }
}
