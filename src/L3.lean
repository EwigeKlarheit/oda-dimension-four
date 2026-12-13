import L2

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

def Hit (S : Smooth V I) (z : L4) (i j : I) (t s : ℤ) :=
  ∃ x ∈ S.plank i j 0 t, z-x ∈ S.plank i j 1 s

omit [Fintype I] in
theorem Hit.split (H : S.Hit z i j t s) : Split V z := by
  obtain ⟨x,hx,hy⟩ := H
  exact ⟨x,z-x,hx.1,hy.1,add_sub_cancel _ _⟩

structure Bid (S : Smooth V I) (z : L4) (i j h k : I) (t s a b m : ℤ) : Prop where
  min : ∀ y∈S.plank i j 1 s, m ≤ a*S.sl h y+b*S.sl k y
  edge : ∃ x∈S.plank i j 1 s, ∃ y∈S.plank i j 1 s, x≠y ∧
    a*S.sl h x+b*S.sl k x=m ∧ a*S.sl h y+b*S.sl k y=m
  face : ∃ p, S.Faced i j 0 t p ∧ (∀ x:L4, p≠embed x) ∧
    (a:ℝ)*(bank S h).r p+b*(bank S k).r p = ((a*S.D z h+b*S.D z k-m:ℤ):ℝ)

def Feed (S : Smooth V I) (z : L4) (i j h k : I) (t a b m : ℤ) :=
  ∃ x∈S.plank i j 0 t, ∃ y∈S.plank i j 0 t, x≠y ∧
    a*S.sl h x+b*S.sl k x=a*S.sl h y+b*S.sl k y ∧
    a*S.sl h x+b*S.sl k x≤a*S.D z h+b*S.D z k-m

theorem Bid.swap (A : S.Bid z i j h k t s a b m) : S.Bid z i j k h t s b a m := by
  constructor
  · intro x hx;rw [add_comm];exact A.min x hx
  · obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := A.edge
    exact ⟨x,hx,y,hy,hn,by rw [add_comm,h₁],by rw [add_comm,h₂]⟩
  obtain ⟨p,hp,hn,he⟩ := A.face
  exact ⟨p,hp,hn,by rw [add_comm,he,add_comm (b*S.D z k)]⟩

omit [Fintype I] in
theorem Feed.swap (A : S.Feed z i j h k t a b m) : S.Feed z i j k h t b a m := by
  obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := A
  exact ⟨x,hx,y,hy,hn,by rw [add_comm,h₁,add_comm],by rw [add_comm,add_comm (b*S.D z k)];exact h₂⟩

end Oda.Concrete.Smooth

