import J66

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar.Pad
open OdaXII Oda.Assembly
variable {I J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

theorem from_rim {U W : Row} (i : I) (hi : P.critical A B (A i)) (ha : P.Integral A)
    (hn : ∀ x, P.holds A x → 0 ≤ U.s x → 0 ≤ W.s x → False)
    (hb : ∀ q, P.body B q → 0 ≤ U.r q ∧ 0 ≤ W.r q)
    (ht : P.longSide A (A i) → P.chordAt B (A i)) :
    P.grows (A i) U W := by
  obtain ⟨x,y,h,_⟩ := P.straddle A B i hi.1 ha hn hb
  apply P.from_long A B i hi ha hn hb
  apply P.from_chord A B _ hi
  exact ht ⟨x,y,h.hx,h.hy,fun he => h.uy.ne (congrArg U.s he),h.eqx,h.eqy⟩

theorem addition_rim [Fintype I] [Fintype J] (ha : P.Integral A) (hb : P.Integral B)
    {p : R4} (hp : P.body A p) (hp' : P.body B p)
    (chord : ∀ i, P.critical A B (A i) → P.longSide A (A i) → P.chordAt B (A i)) :
    ∃ x, P.holds A x ∧ P.holds B x := by
  by_contra hn
  obtain ⟨i,j,k,l,hi,hj,h⟩ := P.four A B ha hb hp hp' hn
  have hn' (x) (hx : P.holds A x) : 0 ≤ (B k).s x → 0 ≤ (B l).s x → False :=
    h x hx.1 (hx.2 i) (hx.2 j)
  have hb' (q) (hq : P.body B q) := And.intro (hq.2 k) (hq.2 l)
  have hi' := P.from_rim A B i hi ha hn' hb' (chord i hi)
  have hj' := P.from_rim A B j hj ha hn' hb' (chord j hj)
  obtain ⟨m,hm,hm'⟩ := ha.top p hp (B k)
  have hmu : 0 ≤ (B k).s m := by exact_mod_cast (hp'.2 k).trans hm'
  exact P.escape hi' hj' hm.1 (hm.2 i) (hm.2 j) hmu h

end Oda.Concrete.Planar.Pad

