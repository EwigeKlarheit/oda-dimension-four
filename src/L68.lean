import L67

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

def Float (S:Smooth V I) (i j:I) (p:R4) (x:L4) :=
  S.sl i x=0 ∧ S.sl j x=1 ∧ p-embed x∈hull V

def ExactFace (S:Smooth V I) (i j:I) (p:R4) (h:I) :=
  ∃ x,S.Float i j p x ∧ S.sl h x=S.floors p h

open scoped Classical in
def adjusted (S:Smooth V I) (i j:I) (p:R4) (h:I) :=
  if S.ExactFace i j p h then S.floors p h else S.floors p h-1

structure Stamp (S:Smooth V I) (i j h k:I) (p:R4) : Prop where
  corner : ∃ x,S.Float i j p x ∧ S.sl h x=S.adjusted i j p h ∧ S.sl k x=S.adjusted i j p k

omit [Fintype I] in
theorem Stamp.swap {p:R4} (A:S.Stamp i j h k p) : S.Stamp i j k h p:=by
  obtain ⟨x,hx,h₁,h₂⟩:=A.corner;exact ⟨x,hx,h₂,h₁⟩

omit [Fintype I] in
theorem adjusted_le (S:Smooth V I) (i j:I) (p:R4) (h:I):
    (S.adjusted i j p h:ℝ)≤S.pack p h:=by
  apply Int.le_floor.mp
  unfold adjusted floors
  split <;> omega

omit [Fintype I] in
theorem Float.le {p:R4} (H:S.Float i j p x) (h:I) : S.sl h x≤S.floors p h:=by
  have he:=(S.val_hull _).mp H.2.2 h
  rw [val_reflect] at he;exact Int.le_floor.mpr (sub_nonneg.mp he)

omit [Fintype I] in
theorem Float.adjusted {p:R4} (H:S.Float i j p x) (h:I) : S.sl h x≤S.adjusted i j p h:=by
  have hh:=H.le h
  unfold Smooth.adjusted
  split
  · exact hh
  next he=>
    have hn:S.sl h x≠S.floors p h:=fun e=>he ⟨x,H,e⟩
    omega

omit [Fintype I] in
theorem Float.given {p:R4} (H:S.Float i j p x) (he:S.sl h x=S.floors p h):
    S.sl h x=S.adjusted i j p h:=by
  unfold Smooth.adjusted
  rw [if_pos (show S.ExactFace i j p h from ⟨x,H,he⟩)]
  exact he

end Oda.Concrete.Smooth

