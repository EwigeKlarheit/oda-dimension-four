import H7

/-! Lattice Helly in the form needed for two intersecting planar sections. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable {J : Type*} (P : Pad)

theorem escape {X Y U W : Row} (hx : P.grows X U W) (hy : P.grows Y U W)
    {m : L4} (hm : P.site m) (hmx : 0 ≤ X.s m) (hmy : 0 ≤ Y.s m) (hmu : 0 ≤ U.s m) :
    ¬P.blocked X Y U W := by
  obtain ⟨r,e,hr,he,hr',hu,_,h⟩ := hx
  obtain ⟨_,f,_,_,_,hu',_,h'⟩ := hy
  let d := U.n e • r - U.n r • e
  have hd : embed d ∈ P.axis := by
    rw [map_sub,map_zsmul,map_zsmul]
    exact P.axis.sub_mem (P.axis.toAddSubgroup.zsmul_mem hr _)
      (P.axis.toAddSubgroup.zsmul_mem he _)
  have hud : U.n d = 0 := by rw [map_sub,map_zsmul,map_zsmul];simp only [zsmul_eq_mul,Int.cast_id,mul_comm,sub_self]
  have hwd : 0 < W.n d := by
    have hw := (h r hr).mp hr'
    rw [map_sub,map_zsmul,map_zsmul];simpa only [zsmul_eq_mul,Int.cast_id,mul_comm] using hw
  have hxd := (h d hd).mpr (by rw [hud,mul_zero,sub_zero];exact mul_pos hu hwd)
  have hyd := (h' d hd).mpr (by rw [hud,mul_zero,sub_zero];exact mul_pos hu' hwd)
  let n := max (-W.s m) 0
  have hn : 0 ≤ n := le_max_right _ _
  intro hno
  refine hno (m+n • d) ?_ ?_ ?_ ?_ ?_
  · unfold site
    rw [map_add,map_zsmul]
    exact P.add_axis hm (P.axis.toAddSubgroup.zsmul_mem hd _)
  · rw [Row.add,map_zsmul,zsmul_eq_mul,Int.cast_id];exact add_nonneg hmx (mul_nonneg hn hxd.le)
  · rw [Row.add,map_zsmul,zsmul_eq_mul,Int.cast_id];exact add_nonneg hmy (mul_nonneg hn hyd.le)
  · simpa only [Row.add,map_zsmul,hud,smul_zero,add_zero] using hmu
  rw [Row.add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  have : n ≤ n * W.n d := le_mul_of_one_le_right hn (by omega)
  have : -W.s m ≤ n := le_max_left _ _
  omega

theorem addition [Fintype I] [Fintype J] (A : I → Row) (B : J → Row)
    (ha : P.Integral A) (hb : P.Integral B)
    {p : R4} (hp : P.body A p) (hp' : P.body B p)
    (chord : ∀ i, P.critical A B (A i) → P.reach B (A i)) :
    ∃ x, P.holds A x ∧ P.holds B x := by
  by_contra hn
  obtain ⟨i,j,k,l,hi,hj,h⟩ := P.four A B ha hb hp hp' hn
  have hn' (x) (hx : P.holds A x) : 0 ≤ (B k).s x → 0 ≤ (B l).s x → False :=
    h x hx.1 (hx.2 i) (hx.2 j)
  have hb' (q) (hq : P.body B q) := And.intro (hq.2 k) (hq.2 l)
  have hi' := P.from_long A B i hi ha hn' hb' (chord i hi)
  have hj' := P.from_long A B j hj ha hn' hb' (chord j hj)
  obtain ⟨m,hm,hm'⟩ := ha.top p hp (B k)
  have hmu : 0 ≤ (B k).s m := by exact_mod_cast (hp'.2 k).trans hm'
  exact P.escape hi' hj' hm.1 (hm.2 i) (hm.2 j) hmu h

end Pad

end Oda.Concrete.Planar

