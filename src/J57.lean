import J56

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

open Walls Label

omit [Fintype I] in
theorem constraints (t : ℤ) (p : R4) (hp : ∀ a, 0 ≤ (S.slot i j t a).r p) :
    (bump S i h t:ℝ) ≤ (bank S h).r p ∧
    (S.bandFee i h k t:ℝ) ≤ (bank S h).r p + (bank S k).r p := by
  let q : S.Corner i j := ⟨(h,k),v,M⟩
  have a := hp (q,false); have b := hp (q,true)
  rw [slot_h] at a;rw [slot_sum] at b
  exact ⟨sub_nonneg.mp a,sub_nonneg.mp b⟩

theorem objective (f : R4 →ₗ[ℝ] ℝ) {p : R4} {x : L4}
    (hi : (bank S i).r p = S.sl i x) (hj : (bank S j).r p = S.sl j x) :
    f p - f (embed x) =
      ((bank S h).r p - S.sl h x)*f (embed (S.step v h)) +
      ((bank S k).r p - S.sl k x)*f (embed (S.step v k)) := by
  have he (l : I) : -S.normal l (p-embed x) = (bank S l).r p - S.sl l x := by
    simp only [map_sub,bank_real,normal,extend_at,sl,Int.cast_sub];ring
  have hd : p-embed x ∈ axis S i j := by
    rw [mem_axis];constructor
    · exact neg_eq_zero.mp ((he i).trans (sub_eq_zero.mpr hi))
    exact neg_eq_zero.mp ((he j).trans (sub_eq_zero.mpr hj))
  rw [← map_sub,M.eval hd f,he h,he k]

theorem maximal (f : R4 →ₗ[ℝ] ℝ) {p : R4} {x : L4}
    (hi : (bank S i).r p = S.sl i x) (hj : (bank S j).r p = S.sl j x)
    (hp : ∀ a, 0 ≤ (S.slot i j t a).r p) (hh : S.sl h x = bump S i h t)
    (hk : S.sl h x + S.sl k x = S.bandFee i h k t)
    (hf : f (embed (S.step v h)) ≤ f (embed (S.step v k)))
    (hf' : f (embed (S.step v k)) ≤ 0) : f p ≤ f (embed x) := by
  obtain ⟨a,c⟩ := M.constraints t p hp
  rw [← hh] at a;rw [← hk,Int.cast_add] at c
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a) (sub_nonpos.mpr hf)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c) hf'
  linarith only [M.objective f hi hj,h₁,h₂]
end Board

end Oda.Concrete.Smooth

