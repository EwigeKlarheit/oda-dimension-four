import H32

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

def slot (i j : I) := W.four U (S.normal i) (S.normal j)
theorem slot_flip {i j : I} (h : W.slot U i j) : W.slot U j i := by
  intro a b c d
  obtain ⟨x,ha,hb,hc,hd⟩ := h a b d c
  exact ⟨x,ha,hb,hd,hc⟩

theorem slot_of_steps (h : W.pair U) {i j : I} {d e : L4}
    (hd : embed d ∈ W.vert U) (he : embed e ∈ W.vert U)
    (hi : (bank S i).n d = 1) (hi' : (bank S i).n e = 0) (hj : (bank S j).n e = 1) :
    W.slot U i j := by
  simp only [bank,AddMonoidHom.neg_apply] at hi hi' hj
  exact W.wide U h hd he (by rw [normal,extend_at];exact_mod_cast (show S.row i d ≠ 0 by omega))
    (by rw [normal,extend_at];exact_mod_cast (show S.row i e = 0 by omega))
    (by rw [normal,extend_at];exact_mod_cast (show S.row j e ≠ 0 by omega))

structure Track (x : L4) (σ : ℤ) where
  i : I
  j : I
  m : L4
  independent : W.slot U i j
  hi : (bank S i).s x = 0
  hj : (bank S j).s x = 0
  wi : W.p m = σ
  uj : U.p m = σ
  i0 : (bank S i).n m = 0
  j0 : (bank S j).n m = 0

variable [Fintype I]
theorem step_bound {i j : I} {x : L4} (hs : W.slot U i j)
    (hx : embed x ∈ hull V) (hi : (bank S i).s x = 0) (hj : (bank S j).s x = 0)
    (k : I) (hk : (bank S k).s x = 0) (d : L4) (hd : embed d ∈ W.vert U)
    (hdi : (bank S i).n d = 1) (hdj : (bank S j).n d = 0) :
    -1 ≤ (bank S k).n d ∧ (bank S k).n d ≤ 1 := by
  obtain ⟨v,hv⟩ := common S hx
  let R : S.Ridge := ⟨v,i,j,hv i (by rw [Row.at_int,hi,Int.cast_zero]),
    hv j (by rw [Row.at_int,hj,Int.cast_zero])⟩
  simp only [bank,AddMonoidHom.neg_apply] at hdi hdj ⊢
  have h := W.flat_unit U (R:=R) hs k (hv k (by rw [Row.at_int,hk,Int.cast_zero])) d hd
    (show S.row i d = -1 by omega) (show S.row j d = 0 by omega)
  omega

end Oda.Concrete.Smooth.Walls

