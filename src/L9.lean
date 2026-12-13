import L8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem coast_top (hi:S.D z i=1) (hj:S.D z j=t+s)
    (hc : S.Pos i j h k 0 t 0 0) (hb:S.Budget z i j h k s)
    (f : R4 →ₗ[ℝ] ℝ) (hh:f (embed (S.step v h))≤0) (hk:f (embed (S.step v k))≤0) :
    ∃ x∈S.plank i j 0 t, ∃ y∈S.plank i j 1 s, f (embed z)≤f (embed x)+f (embed y) := by
  obtain ⟨x,hx,xi,xj,xh,xk⟩:=hc
  obtain ⟨a,b,⟨y,hy,yi,yj,yh,yk⟩,ha,hb⟩:=hb
  have he (l) : (bank S l).r (embed (z-y)) = ((S.D z l - S.sl l y:ℤ):ℝ) := by
    rw [Row.at_int,bank_int,← S.sl_sub];rfl
  have hv := M.objective f (x:=x) (p:=embed (z-y))
    (by rw [he,hi,xi,yi];norm_num) (by rw [he,hj,xj,yj];norm_num)
  rw [he,he,xh,xk,yh,yk,map_sub,map_sub,Int.cast_zero] at hv
  have h₁:=mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℝ)≤((S.D z h-a:ℤ):ℝ) by exact_mod_cast sub_nonneg.mpr ha) hh
  have h₂:=mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℝ)≤((S.D z k-b:ℤ):ℝ) by exact_mod_cast sub_nonneg.mpr hb) hk
  exact ⟨x,⟨hx,xi,xj⟩,y,⟨hy,yi,yj⟩,by linarith only [hv,h₁,h₂]⟩

open scoped Pointwise

theorem coast (hi:S.D z i=1) (hj:S.D z j=t+s)
    (hc:∀v:V,∀h k,S.Board v i j h k→S.Pos i j h k 0 t 0 0 ∧ ∃n≤1,S.edgeAt i j 0 t h n)
    (hb:∀v:V,∀h k,S.Board v i j h k→S.Budget z i j h k s ∧ S.Oblique z i j h k t s) :
    S.Hit z i j t s := by
  have hf (f:R4 →ₗ[ℝ] ℝ) :
      ∃ x∈S.plank i j 0 t, ∃ y∈S.plank i j 1 s, f (embed z)≤f (embed x)+f (embed y) := by
    obtain ⟨v,h,k,N,hh,hk⟩ := M.summit f
    exact N.coast_top hi hj (hc _ _ _ N).1 (hb _ _ _ N).1 f hh hk
  obtain ⟨x,hx,y,hy,_⟩:=hf 0
  apply M.low_request hi hj ⟨x,hx⟩ ⟨y,hy⟩ (separate (S.plank_fin _ _ _ _) (S.plank_fin _ _ _ _) hf)
  intro v h k N a b m ha hb' he A
  rcases ha.eq_or_lt with rfl|ha
  · exact (A.swap.axial (by omega) N.swap (hc _ _ _ N.swap).1 (hc _ _ _ N.swap).2).swap
  rcases hb'.eq_or_lt with rfl|hb'
  · exact A.axial ha N (hc _ _ _ N).1 (hc _ _ _ N).2
  exact (hb _ _ _ N).2 _ _ _ ha hb' A

end Board

end Oda.Concrete.Smooth

