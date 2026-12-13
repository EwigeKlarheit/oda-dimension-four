import J60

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

omit [Fintype I] in
theorem cheaper (W : S.Terrace i j t r) :
    ∃ x ∈ S.plank i j t r, S.sl h x ≤ 1 ∧ S.sl k x ≤ 1 := by
  obtain ⟨x,hx,_,he⟩ := W.rich _ _ _ M
  have := (S.sl_iff _).mp hx.1 h;have := (S.sl_iff _).mp hx.1 k
  have := S.fee_bound i h k t
  exact ⟨x,hx,by omega,by omega⟩

theorem bound_sum (hd : ∀ i, 3 ≤ S.D z i) {u s : ℤ}
    (W : S.Terrace i j t r) (U : S.Terrace i j u s)
    (hi : S.D z i=t+u) (hj : S.D z j=r+s)
    (f : R4 →ₗ[ℝ] ℝ)
    (hh : f (embed (S.step v h)) ≤ 0) (hk : f (embed (S.step v k)) ≤ 0) :
    ∃ x ∈ S.plank i j t r, ∃ y ∈ S.plank i j u s, f (embed z) ≤ f (embed x) + f (embed y) := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := M.cheaper W
  obtain ⟨y,hy,hy₁,hy₂⟩ := M.cheaper U
  have he (l) : (Walls.bank S l).r (embed (z-y)) = ((S.D z l - S.sl l y:ℤ):ℝ) := by
    rw [Row.at_int,Walls.bank_int,← S.sl_sub];rfl
  have hc : f (embed (z-y)) ≤ f (embed x) := by
    apply sub_nonpos.mp
    rw [M.objective f (x:=x) (by rw [he,hi,hx.2.1,hy.2.1,add_sub_cancel_right])
      (by rw [he,hj,hx.2.2,hy.2.2,add_sub_cancel_right]),he,he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by
      exact_mod_cast (show S.sl h x ≤ S.D z h - S.sl h y by have := hd h;omega))) hh)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by
      exact_mod_cast (show S.sl k x ≤ S.D z k - S.sl k y by have := hd k;omega))) hk)
  rw [map_sub,map_sub] at hc
  exact ⟨x,hx,y,hy,sub_le_iff_le_add.mp hc⟩
end Board

end Oda.Concrete.Smooth

