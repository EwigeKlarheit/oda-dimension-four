import Pairlift

/-! Three independent pairs and any nonvertical actual row give a
unimodular four-row frame, by lifting at a wall contact. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}

namespace Walls
variable (W U T : S.Walls z)

def onto4 (r : I) := ∀ a b c d : ℝ, ∃ w : R4,
  W.f w = a ∧ U.f w = b ∧ T.f w = c ∧ S.normal r w = d

def int4 (r : I) := ∀ a b c d : ℤ, ∃ w : L4,
  W.p w = a ∧ U.p w = b ∧ T.p w = c ∧ S.row r w = d

theorem swap_f (x : R4) : W.swap.f x = -W.f x := by
  simp [f,normal,swap,W.neg]

theorem swap_p (x : L4) : W.swap.p x = -W.p x := by
  simp [p,swap,W.neg]

theorem wall_lift [Fintype I] {r : I} (h : W.onto4 U T r) {v : V}
    (hv : S.row r v = S.height r) (hw : S.row W.a v = S.height W.a) : W.int4 U T r := by
  have hn : W.a ≠ r := by
    obtain ⟨w,hw',_,_,hr⟩ := h 0 0 0 1
    intro he
    unfold f at hw'
    rw [he,hr] at hw'
    exact one_ne_zero hw'
  let R : S.Ridge := ⟨v,W.a,r,hw,hv⟩
  have hs : U.onto2 T R := by
    intro a b
    obtain ⟨w,h₁,h₂,h₃,h₄⟩ := h 0 a b 0
    exact ⟨w,⟨h₁,h₄⟩,h₂,h₃⟩
  intro a b c d
  let x := (-a) • S.step v W.a + (-d) • S.step v r
  obtain ⟨w,hw₁,hw₂,hw₃,hw₄⟩ := U.two_lift T R hs (b-U.p x) (c-T.p x)
  change S.row W.a w = 0 at hw₁
  change S.row r w = 0 at hw₂
  have h₁ : S.row W.a x = a := by
    have hs₁ := S.off_step v W.a r hw hn
    rw [normal,extend_at] at hs₁
    unfold x
    rw [map_add,map_zsmul,map_zsmul,show S.row W.a (S.step v r) = 0 by exact_mod_cast hs₁,
      show S.row W.a (S.step v W.a) = -1 by rw [step,if_pos hw,S.dual _ _ hw]]
    simp
  have h₂ : S.row r x = d := by
    have hs₁ := S.off_step v r W.a hv hn.symm
    rw [normal,extend_at] at hs₁
    unfold x
    rw [map_add,map_zsmul,map_zsmul,show S.row r (S.step v W.a) = 0 by exact_mod_cast hs₁,
      show S.row r (S.step v r) = -1 by rw [step,if_pos hv,S.dual _ _ hv]]
    simp
  exact ⟨x+w,by rw [p,map_add,h₁,hw₁,add_zero],by rw [map_add,hw₃];omega,
    by rw [map_add,hw₄];omega,by rw [map_add,h₂,hw₂,add_zero]⟩

theorem any_wall [Fintype I] {r : I} (h : W.onto4 U T r) (hc : W.touches r) :
    W.int4 U T r := by
  obtain ⟨v,hv,hw|hw⟩ := hc
  · exact W.wall_lift U T h hv ((S.level_zero _ _).mp hw)
  have h' : W.swap.onto4 U T r := by
    intro a b c d
    obtain ⟨w,h₁,h₂,h₃,h₄⟩ := h (-a) b c d
    exact ⟨w,by rw [W.swap_f,h₁,neg_neg],h₂,h₃,h₄⟩
  intro a b c d
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := W.swap.wall_lift U T h' hv ((S.level_zero _ _).mp hw) (-a) b c d
  rw [W.swap_p] at h₁
  exact ⟨w,neg_inj.mp h₁,h₂,h₃,h₄⟩

theorem lift4 [Fintype I] {r : I} (h : W.onto4 U T r) : W.int4 U T r := by
  have hsep : ∀ i, i=W.a ∨ i=W.b → i ≠ U.a ∧ i ≠ U.b := by
    obtain ⟨w,h₁,h₂,_⟩ := h 1 0 0 0
    have hb : S.normal W.b w = -1 := (W.swap_f w).trans (by rw [h₁])
    have hb' : S.normal U.b w = 0 := (U.swap_f w).trans (by rw [h₂,neg_zero])
    unfold f at h₁ h₂
    intro i hi
    have he : S.normal i w ≠ 0 := by rcases hi with h'|h' <;> rw [h'] <;> linarith
    exact ⟨fun h' => he (by rw [h',h₂]),fun h' => he (by rw [h',hb'])⟩
  rcases W.meet U hsep r with h'|h'
  · exact W.any_wall U T h h'
  have hf : U.onto4 W T r := by
    intro a b c d
    obtain ⟨w,h₁,h₂,h₃,h₄⟩ := h b a c d
    exact ⟨w,h₂,h₁,h₃,h₄⟩
  intro a b c d
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := U.any_wall W T hf h' b a c d
  exact ⟨w,h₂,h₁,h₃,h₄⟩

end Walls
end Oda.Concrete.Smooth
