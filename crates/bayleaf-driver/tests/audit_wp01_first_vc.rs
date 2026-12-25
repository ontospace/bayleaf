//! Regression test for EXT-16. It must stay the only test in this file: it checks the first VC
//! that a process gives to Z3.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

/// `vstte2012/RingBufferAuto.dfy` from the Dafny test suite, without comments. A smaller program
/// does not show the defect.
const RING_BUFFER: &str = r"
class {:autocontracts} RingBuffer<T(0)>
{
  ghost var Contents: seq<T>
  ghost var N: nat
  var data: array<T>
  var start: nat
  var len: nat
  ghost predicate Valid()
  {
    data.Length == N &&
    (N == 0 ==> len == start == 0 && Contents == []) &&
    (N != 0 ==> len <= N && start < N) &&
    Contents == if start + len <= N then data[start..start+len]
                                    else data[start..] + data[..start+len-N]
  }
  constructor Create(n: nat)
    ensures Contents == [] && N == n
  {
    data := new T[n];
    start, len := 0, 0;
    Contents, N := [], n;
  }
  method Clear()
    ensures Contents == [] && N == old(N)
  {
    len := 0;
    Contents := [];
  }
  method Head() returns (x: T)
    requires Contents != []
    ensures x == Contents[0]
  {
    x := data[start];
  }
  method Enqueue(x: T)
    requires |Contents| != N
    ensures Contents == old(Contents) + [x] && N == old(N)
  {
    var nextEmpty := if start + len < data.Length
                     then start + len else start + len - data.Length;
    data[nextEmpty] := x;
    len := len + 1;
    Contents := Contents + [x];
  }
  method ResizingEnqueue(x: T)
    ensures Contents == old(Contents) + [x] && N >= old(N)
  {
    if data.Length == len {
      var more := data.Length + 1;
      var d := new T[data.Length + more];
      forall i | 0 <= i < data.Length {
        d[if i < start then i else i + more] := data[i];
      }
      N, data, start := N + more, d, if len == 0 then 0 else start + more;
    }
    var nextEmpty := if start + len < data.Length
                     then start + len else start + len - data.Length;
    data[nextEmpty] := x;
    len := len + 1;
    Contents := Contents + [x];
  }
  method Dequeue() returns (x: T)
    requires Contents != []
    ensures x == old(Contents)[0] && Contents == old(Contents)[1..] && N == old(N)
  {
    x := data[start];  assert x == Contents[0];
    start, len := if start + 1 == data.Length then 0 else start + 1, len - 1;
    Contents := Contents[1..];
  }
}
method TestHarness(x: int, y: int, z: int)
{
  var b := new RingBuffer.Create(2);
  b.Enqueue(x);
  b.Enqueue(y);
  var h := b.Dequeue();  assert h == x;
  b.Enqueue(z);
  h := b.Dequeue();  assert h == y;
  h := b.Dequeue();  assert h == z;
}
";

/// The proof of `Clear` takes some milliseconds on the first solver of a Z3 context and does not
/// end on a later one. `ResizingEnqueue` needs 3 to 27 million resource units.
#[test]
fn ext_16_first_vc_of_a_process_has_a_new_z3_context() {
    for method in ["Clear", "ResizingEnqueue"] {
        let filter = format!("--filter-symbol=RingBuffer.{method}");
        // The limit only stops a search that does not end; the proofs need much less.
        let opts = parse_cli_args([
            "verify",
            "--no-cache",
            "--stdin",
            "--verification-time-limit:60",
            filter.as_str(),
        ])
        .expect("parse opts");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(RING_BUFFER.to_owned()), &mut out);
        let out = String::from_utf8_lossy(&out);
        assert_eq!(exit, ExitValue::Success, "{method}: {out}");
        assert!(out.contains("2 verified, 0 errors"), "{method}: {out}");
    }
}
