import K127

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Tight
variable (A:S.Tight z i j h m x)
include A

theorem on_grid (hh:S.sl h x=0) (k:I) : S.Pos i j h k 1 2 0 (S.sl k x) :=
  ⟨x,A.real.1,A.real.2.1,A.real.2.2,hh,rfl⟩

theorem exposed (hh:S.sl h x=0) (hk:S.sl k x=b) (P:S.Pos i j h k 1 2 1 a)
    (he : ∀ p q, S.Pos i j h k 1 2 p q → b≤(b-a)*p+q) : S.Stroll i j h k x := by
  apply A.step P (by omega)
  intro p q Q _
  rw [hh,hk]
  linarith only [he p q Q]

theorem sharing (M:S.Board v i j h k) (C:S.PairedList i j h k)
    (hh:S.sl h x=0) : m=0 ∧ ∃b,S.Pos i j h k 2 1 0 b ∧ S.sl k x<b := by
  obtain ⟨a,b,U,ha,_⟩ := C (by decide) (A.on_grid hh k)
  have hm : m=0 := by
    have := A.low_y (U (t:=2) (s:=1) (by decide) (by decide) (by decide))
    have := A.min_pos;omega
  subst m
  obtain ⟨u,d,P,Q,hu⟩ := M.reach_min A
  obtain ⟨a',b',U',ha',hb'⟩ := C (by decide) P
  have := (A.fixed (U' (t:=1) (s:=2) (by decide) (by decide) (by decide)) (by omega)).2
  exact ⟨rfl,d,Q,by omega⟩

end Tight

end Oda.Concrete.Smooth

