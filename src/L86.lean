import L85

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

theorem Blank.cover {p:R4} (X:S.Blank v i j h k) (R:S.Outside z i)
    (ht:S.Tall i) (H:S.InnerRim i j p):S.Receive i j p :=by
  by_contra hn
  rcases X.short with no|no
  · obtain ⟨_,_,_,_,_,U⟩:=X.pyramid R ht H hn no
    exact hn (U.peak.covered R ht H)
  obtain ⟨_,_,_,_,_,U⟩:=X.swap.pyramid R ht H hn no
  exact hn (U.peak.covered R ht H)

theorem Outside.backward (R:S.Outside z i) : S.Prescribe z i 0:=by
  by_cases ht:S.Tall i
  · apply R.at_inner
    intro j p H
    by_cases h:S.Receive i j p
    · obtain ⟨x,hx,he⟩:=h
      exact ⟨_,hx.1,hx.2.1,he⟩
    rcases R.inner_choice ht H h with ⟨_,_,_,X⟩|⟨x,hx,he⟩
    · exact (h (X.cover R ht H)).elim
    exact ⟨_,hx.1,hx.2.1,he⟩
  exact R.reverse_short ht

theorem Outside.prescriptions (R:S.Outside z i) :
    S.Prescribe z i 0 ∧ S.Prescribe z i 1:=⟨R.backward,R.forward⟩

end Oda.Concrete.Smooth

