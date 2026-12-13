import K54

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Check (S : Smooth V I) (z : L4) (i j h : I) (m : ℤ) : Prop where
  min : ∀ y∈S.plank i j 2 1, m ≤ S.sl h y
  edge : S.edgeAt i j 2 1 h m
  face : ∃ p, S.Faced i j 1 2 p ∧ (∀ x:L4, p≠embed x) ∧
    (bank S h).r p = ((S.D z h-m:ℤ):ℝ)

def Price (S : Smooth V I) (z : L4) (i j h : I) (m : ℤ) :=
  ∃ n ≤ S.D z h-m, S.edgeAt i j 1 2 h n

theorem Check.ask (A : S.Check z i j h m) (k : I) : S.Ask z i j h k 1 0 m := by
  obtain ⟨x,hx,y,hy,hn,hh,hk⟩ := A.edge
  obtain ⟨p,hp,he,hc⟩ := A.face
  exact ⟨fun y hy => by simpa using A.min y hy,
    ⟨x,hx,y,hy,hn,by simp [hh],by simp [hk]⟩,⟨p,hp,he,by simpa using hc⟩⟩

theorem Ask.axis (A : S.Ask z i j h k a 0 m) (ha : 0<a) :
    ∃ n, m=a*n ∧ S.Check z i j h n := by
  obtain ⟨x,hx,y,hy,hn,hh,hk⟩ := A.edge
  obtain ⟨p,hp,he,hc⟩ := A.face
  simp only [zero_mul,add_zero] at hh hk
  subst m
  refine ⟨_,rfl,?_,⟨x,hx,y,hy,hn,rfl,mul_left_cancel₀ ha.ne' hk⟩,⟨p,hp,he,?_⟩⟩
  · intro u hu
    have hm := A.min u hu
    rw [zero_mul,add_zero] at hm
    exact le_of_mul_le_mul_left hm ha
  apply mul_left_cancel₀ (show (a:ℝ)≠0 by exact_mod_cast ha.ne')
  push_cast at hc ⊢
  linarith only [hc]

omit [Fintype I] in
theorem Price.offer (k : I) (h' : S.Price z i j h m) (ha : 0<a) :
    S.Offer z i j h k a 0 (a*m) := by
  obtain ⟨n,hn,x,hx,y,hy,he,h₁,h₂⟩ := h'
  refine ⟨x,hx,y,hy,he,by rw [h₁,h₂,zero_mul,zero_mul],?_⟩
  rw [h₁,zero_mul,add_zero,zero_mul,add_zero,← mul_sub];exact mul_le_mul_of_nonneg_left hn ha.le

end Oda.Concrete.Smooth

