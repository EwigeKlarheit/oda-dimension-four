import J34

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L


structure Ends (S : Smooth V I) (i : I) (T : Finset I) (v w : V) (p q : I) : Prop where
  left : S.level i v = 0
  right : S.level i w = 0
  lp : p ∈ extra S i T v
  rq : q ∈ extra S i T w
  diff : p ≠ q

theorem both_ends (hm : T.card=3) : ∃ v w p q, Ends S i T v w p q := by
  obtain ⟨v,hv⟩ := S.touches i
  have hi := (S.level_zero _ _).mpr hv
  have hh := L.extra_count hi
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (extra S i T v).card by omega)
  obtain ⟨h₁,h₂,_⟩ := extra_iff.mp hp
  have ht := (S.level_zero _ _).mp h₁
  obtain ⟨w,k,hk,hw⟩ := S.edge_exists v p ht
  have hi' := S.base_edge hi ht h₂ hw
  have hh' := L.extra_count hi'
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (extra S i T w).card by omega)
  refine ⟨v,w,p,q,hi,hi',hp,hq,?_⟩
  rintro rfl
  have he := (extra_iff.mp hq).1
  rw [level,hw,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,S.coeff_unit h₁,ht] at he;omega

variable {v w : V} {p q : I} (hm : T.card=3) (E : Ends S i T v w p q)
include hm E

theorem cover_ends {u : V} (hu : S.level i u = 0) {r} (hr : r ∈ extra S i T u) :
    r=p ∨ r=q := by
  by_contra! hn
  have h₁ := L.across hm E.left E.lp E.right E.rq E.diff.symm
  have h₂ := L.across hm E.right E.rq hu hr hn.2
  have h₃ := L.across hm E.left E.lp hu hr hn.1
  obtain ⟨ha,hb⟩ := L.flat E.left E.lp
  have hx := L.line hm E.right E.rq (S.step v p) ha hb
  have ha' := congrArg (S.row r) hx
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,h₁,h₂,h₃] at ha';omega

theorem no_ties (u : V) (hu : S.level i u = 0) : 1 ≤ S.level p u + S.level q u := by
  have hn : ¬(S.level p u=0 ∧ S.level q u=0) :=
    fun h => E.diff (L.sole hm hu (extra_iff.mpr ⟨h.2,(extra_iff.mp E.rq).2⟩)
      (extra_iff.mpr ⟨h.1,(extra_iff.mp E.lp).2⟩))
  have := S.level_nonneg p u;have := S.level_nonneg q u;omega

end Label

end Oda.Concrete.Smooth

