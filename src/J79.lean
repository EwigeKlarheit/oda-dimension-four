import J78

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M

theorem chord_one (hf : S.freeLine i j t r h)
    (hn : ¬ S.edgeAt i j t r h 0)
    (h₀ : ∀ w : V, ∀ a, S.Board w i j h a →
      ∃ x ∈ S.plank i j t r, S.sl h x=0 ∧ S.sl a x=0)
    (h₁ : ∀ w : V, ∀ a, S.Board w i j h a → S.unitAt i j t r h a) :
    S.edgeAt i j t r h 1 := by
  obtain ⟨w,l,N,he,_⟩ := M.side_next
  obtain ⟨x,hx,hh,hk⟩ := h₀ _ _ M
  obtain ⟨y,hy,hhy,hl⟩ := h₀ _ _ N
  have hxy : x=y := by by_contra ha;exact hn ⟨x,hx,y,hy,ha,hh,hhy⟩
  subst y
  have hc := M.inward N he hf hx hh hk hl
  obtain ⟨u,hu,hu₁,hu₂⟩ := h₁ _ _ M
  obtain ⟨w,hw,hw₁,hw₂⟩ := h₁ _ _ N
  refine ⟨u,hu,w,hw,?_,hu₁,hw₁⟩
  intro e;subst w
  have ha := M.axis_sl (hu.2.1.trans hx.2.1.symm) (hu.2.2.trans hx.2.2.symm) l
  rw [hh,hk,hl,hu₁,hu₂,hw₂,sub_zero,one_mul,sub_zero,zero_mul,add_zero,zero_add] at ha
  unfold speed at ha;omega

theorem release (hx : x ∈ S.plank i j t r) (hy : y ∈ S.plank i j t r)
    (hh : S.sl h x=0) (hk : S.sl k x=0) (hh' : 1 ≤ S.sl h y) (hk' : S.sl k y=0) :
    S.unitAt i j t r h k := by
  have he := M.swap.rotate.rotate.tandem (hy.2.1.trans hx.2.1.symm)
    (hy.2.2.trans hx.2.2.symm) (hk'.trans hk.symm)
  have hz : Site V 1 (x+S.step v h) := by
    simpa only [one_smul] using S.segment hx.1 hy.1 he (show (0:ℤ)≤1 by omega) (by omega)
  refine ⟨x+S.step v h,⟨hz,?_,?_⟩,?_,?_⟩
  · rw [S.sl_add,hx.2.1,S.coeff_zero M.i0 M.ih,sub_zero]
  · rw [S.sl_add,hx.2.2,S.coeff_zero M.j0 M.jh,sub_zero]
  · rw [S.sl_add,hh,S.coeff_unit M.h0];omega
  rw [S.sl_add,hk,S.coeff_zero M.k0 M.hk.symm,sub_zero]
end Board

end Oda.Concrete.Smooth

