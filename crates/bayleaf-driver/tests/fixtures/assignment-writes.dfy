method A(a:array<int>,x:int,m:map<int,int>) { a[0] := m[x]; }
method B(a:array<int>,x:int,m:map<int,int>) modifies a { a[0] := m[x]; }
method C(a:array<int>,x:int) { a[0] := 1/x; }
method D(a:array<int>,x:int) modifies a { a[0] := 1/x; }
method E(a:array<int>,x:int,m:map<int,int>) requires a.Length>0 { a[0] := m[x]; }
method F(a:array<int>,x:int,m:map<int,int>) modifies a requires a.Length>0 { a[0] := m[x]; }
