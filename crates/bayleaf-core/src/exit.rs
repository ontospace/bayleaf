/// Upstream Dafny nightly process exit codes (`DafnyDriver.ExitValue`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ExitValue {
    Success = 0,
    PreprocessingError = 1,
    DafnyError = 2,
    CompileError = 3,
    VerificationError = 4,
    FormatError = 5,
}

impl ExitValue {
    #[must_use]
    pub const fn code(self) -> i32 {
        self as i32
    }
}
