import M28

set_option autoImplicit false
namespace Oda.Concrete.White
variable {d m n : ℤ} {A B C : ℤ → ℤ}

namespace Cluster
variable (H:Cluster d A B C)
include H

theorem mate (ha:A m=d-1) (hb:B 1>B m) (hs:1<B m ∧ 1<C m) (hn:B n=d-1)
    (ht:1<C n ∧ 1<A n) :
    C n<C 1 ∧ C 1+1<C (m+n) := by
  have :=H.a.pos;have := H.cap;have := H.rot.cap
  have ws:=H.one_small m (by omega) (by omega)
  have wt:=H.rot.one_small n (by omega) (by omega)
  have eq:B (m+n)=B m-1:=by
    have :=H.b.add m n; have :=H.b.hi (m+n); omega
  have wu:=H.rot.one_small (m+n) (by omega) (by omega)
  have ea:A (m+n)≤A n:=by
    have :=H.a.add m n; have :=H.a.hi (m+n); omega
  have h₁ : C 1<C m:=by omega
  have h₂ : C n<C 1:=by omega
  have h₃ : C 1<C (m+n):=by omega
  have :=H.c.add m n
  have :=H.c.hi m
  omega

theorem cycle (l m n:ℤ)
    (hl:A l=d-1) (h:B l<B 1) (hs:1<B l ∧ 1<C l)
    (hm:B m=d-1) (ht:1<C m ∧ 1<A m)
    (hn:C n=d-1) (hu:1<A n ∧ 1<B n) : False := by
  obtain ⟨hc,ec⟩:=H.mate hl h hs hm ht
  obtain ⟨ha,ea⟩:=H.rot.mate hm hc ht hn hu
  obtain ⟨_,eb⟩:=H.rot.rot.mate hn ha hu hl hs
  have ax:A 1<A (l+m+n):=by
    rw[show l+m+n=m+n+l by ring]
    have :=H.a.add (m+n) l; have :=H.a.pos;omega
  have bx:B 1<B (l+m+n):=by
    rw[show l+m+n=n+l+m by ring]
    have :=H.b.add (n+l) m; have :=H.a.pos;omega
  have cx:C 1<C (l+m+n):=by
    have :=H.c.add (l+m) n; have :=H.a.pos;omega
  have :=H.x
  have :=H.one_small (l+m+n) (by omega) (by omega)
  omega

end Cluster

end Oda.Concrete.White

