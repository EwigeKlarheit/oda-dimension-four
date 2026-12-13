import L47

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

theorem three_slide {a b m:ℤ} {x y u t d:ℝ} (hc:a+b+m=c)
    (hd:1≤d) (ht:0≤t) (he:x+y+u=2+(c:ℝ)+d*t)
    (hm:max (x-a) (max (y-b) (u-m))=1) :
    t≤1 ∧ (a:ℝ)≤x ∧ (b:ℝ)≤y ∧ (m:ℝ)≤u ∧ 1+c ≤ ⌊x⌋+⌊y⌋+⌊u⌋ :=by
  have hr : (a:ℝ)+b+m=c:=by exact_mod_cast hc
  obtain ⟨hx,hy,hu⟩:=(show x-a≤1 ∧ y-b≤1 ∧ u-m≤1 by simpa only [max_le_iff] using hm.le)
  have hd':t≤d*t:=le_mul_of_one_le_left ht hd
  have h₁:(a:ℝ)≤x:=by linarith only [hr,he,hy,hu,hd',ht]
  have h₂:(b:ℝ)≤y:=by linarith only [hr,he,hx,hu,hd',ht]
  have h₃:(m:ℝ)≤u:=by linarith only [hr,he,hx,hy,hd',ht]
  refine ⟨by linarith only [hr,he,hx,hy,hu,hd'],h₁,h₂,h₃,?_⟩
  have hf₁:=Int.le_floor.mpr h₁
  have hf₂:=Int.le_floor.mpr h₂
  have hf₃:=Int.le_floor.mpr h₃
  rcases (show 1≤x-a∨1≤y-b∨1≤u-m by simpa only [le_max_iff] using hm.ge) with h|h|h
  · have :a+1≤⌊x⌋:=Int.le_floor.mpr (by push_cast;linarith only [h])
    omega
  · have :b+1≤⌊y⌋:=Int.le_floor.mpr (by push_cast;linarith only [h])
    omega
  have :m+1≤⌊u⌋:=Int.le_floor.mpr (by push_cast;linarith only [h])
  omega

end Oda.Concrete.Smooth

