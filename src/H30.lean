import H29

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

theorem reverse_pair (h : W.pair U) : W.swap.pair U.swap := by
  intro x y
  obtain ⟨r,hr,hr'⟩ := h (-x) (-y)
  exact ⟨r,by rw [swap_f,hr,neg_neg],by rw [swap_f,hr',neg_neg]⟩

theorem reverse_width : S.height W.a + S.height W.b = 3 := by
  have h := W.da
  have h' := W.db
  unfold D at h h'
  rw [W.neg,AddMonoidHom.neg_apply] at h';omega

structure Over (m : ℤ) where
  x : L4
  first : W.p x = S.height W.a-m
  second : U.p x = S.height U.a-m
  inside : ∀ i, 0 < (bank S i).s x

variable [Fintype I]
theorem both (h : W.pair U) (hd : ∀ i, 3 ≤ S.D z i) :
    Nonempty (W.Over U 1) ∧ Nonempty (W.Over U 2) := by
  obtain ⟨x,hx,hx',hx''⟩ := W.low U h hd
  obtain ⟨y,hy,hy',hy''⟩ := W.swap.low U.swap (W.reverse_pair U h) hd
  rw [swap_p] at hy hy'
  change -W.p y = S.height W.b-1 at hy
  change -U.p y = S.height U.b-1 at hy'
  have := W.reverse_width
  have := U.reverse_width
  exact ⟨⟨x,hx,hx',hx''⟩,⟨y,by omega,by omega,hy''⟩⟩

def fiber (m : ℝ) (p : R4) := p ∈ hull V ∧
    W.f p = (S.height W.a:ℝ)-m ∧ U.f p = (S.height U.a:ℝ)-m

namespace Over
variable {W U} {m : ℤ} (A : W.Over U m) (h : W.pair U)
def pad := W.deck U h A.x

theorem axis : (A.pad h).axis = W.vert U := W.deck_axis U h A.x

theorem body {p : R4} :
    (A.pad h).body (bank S) p ↔ W.fiber U m p := by
  rw [Pad.body,pad,deck_on,A.first,A.second,bank_hull,fiber,and_comm]
  push_cast; rfl

theorem center : (A.pad h).site A.x := (W.deck_site U h A.x _).mpr ⟨rfl,rfl⟩

theorem top (f : R4 →ₗ[ℝ] ℝ) :
    ∃ M : (A.pad h).Tip (bank S), (∀ p, W.fiber U m p → f p ≤ f (embed M.x)) ∧
    (A.pad h).site (M.x+M.d+M.e) ∧ ∀ j, 0 < (bank S j).s (M.x+M.d+M.e) := by
  obtain ⟨M,hm,hi⟩ := (A.pad h).top_tip (bank S) (W.deck_room U h _) (W.deck_bounded U h _)
    (W.deck_regular U h _) ⟨A.x,A.center h,A.inside⟩ f
  exact ⟨M,fun p hp => hm p ((A.body h).mpr hp),hi⟩
end Over

end Oda.Concrete.Smooth.Walls

