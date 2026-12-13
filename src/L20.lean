import L19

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

namespace Extremes
variable (E:S.Extremes i p v w)
include E

theorem width_three (R:S.Outside z i) (hp:S.ActiveRow i p) (ht:S.Tall i) :
    3 ≤ p (S.firstSite v i)-p (S.firstSite w i) := by
  by_contra! h
  have hh:=E.reach ht;have hw:=E.total R hp
  have H₀:=E.upper R hp
  have H₁:=E.lower R hp
  obtain ⟨j,hj,hj'⟩:= H₀.2 (by have :=H₁.1;omega)
  obtain ⟨k,_,hk'⟩:= H₁.2 (by have :=H₀.1;omega)
  apply impossible_wall (k:=k) hj ht
  intro d
  have h₂: p v-p w=4:=by omega
  have h₃: S.speed v p i + S.speed w (-p) i=2:=by rw [motion];omega
  linarith only [hj' d,hk' d,h₂,congrArg (fun n=>n*S.sl i d) h₃]

theorem width_actual (R:S.Outside z i) (hp:S.ActiveRow i p) (ht:S.Tall i) :
    ∃ x y, Site V 1 x ∧ Site V 1 y ∧ S.sl i x=1 ∧ S.sl i y=1 ∧ 3≤p x-p y :=
  ⟨_,_,S.unit_site v i,S.unit_site w i,S.first_main E.left,S.first_main E.right,E.width_three R hp ht⟩

end Extremes

end Oda.Concrete.Smooth

