import L31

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

theorem cost_chord {p:R4} (hp:S.Faced i j t s p)
    (hn:∀ x:L4,p≠embed x) (he:(bank S h).r p=m) (hnon:(S.plank i j t s).Nonempty)
    (bound:∀y∈S.plank i j t s,m≤S.sl h y) :
    S.edgeAt i j t s h m :=by
  let R:Row:=⟨-S.row h,S.height h-m⟩
  have eval(y:L4):R.s y=S.sl h y-m:=by simp [R,Row.s,sl];ring
  have nonneg(y) (hy:y∈S.plank i j t s) : 0≤R.s y:=by rw [eval];exact sub_nonneg.mpr (bound _ hy)
  have eq:R.r p=0:=by
    rw [bank_real] at he;unfold normal at he
    simp [R,Row.r];linarith
  obtain ⟨u,hu,h₁,w₁⟩:=M.rail_side hnon hp nonneg eq (S.normal k)
  obtain ⟨w,hw,h₂,w₂⟩:=M.rail_side hnon hp nonneg eq (-S.normal k)
  rw [eval,sub_eq_zero] at h₁ h₂
  refine ⟨u,hu,w,hw,?_,h₁,h₂⟩
  rintro rfl
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff] at w₂
  obtain ⟨y,hy⟩:=M.chart_int hp he (n:=S.sl k u) (by rw [← bank_at,bank_real,bank_real,le_antisymm w₁ w₂])
  exact hn y hy

theorem line_zero {p:R4} (hp:S.Faced i j t s p) (hn:∀ x:L4,p≠embed x)
    (he:(bank S h).r p=m) (hnon:(S.plank i j t s).Nonempty)
    (hk:∀y∈S.plank i j t s,S.sl k y=0) : False :=by
  obtain ⟨u,hu,w₁⟩:=M.rail_top hp hnon (S.normal k)
  obtain ⟨w,hw,w₂⟩:=M.rail_top hp hnon (-S.normal k)
  rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff] at w₂
  have hz (x) (hx:x∈S.plank i j t s):S.normal k (embed x)=S.height k:=by
    rw [normal,extend_at];exact_mod_cast (sub_eq_zero.mp (hk _ hx)).symm
  rw [hz _ hu] at w₁
  rw [hz _ hw] at w₂
  obtain ⟨y,hy⟩:=M.chart_int hp he (n:=0) (by rw [bank_real,le_antisymm w₁ w₂];simp)
  exact hn y hy

end Board

end Oda.Concrete.Smooth

