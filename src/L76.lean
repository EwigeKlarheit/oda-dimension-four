import L75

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

theorem Outside.inner_choice (R:S.Outside z i) (ht:S.Tall i) {p:R4}
    (H:S.InnerRim i j p) (hn:¬S.Receive i j p) :
    (∃v:V,∃h k,S.Blank v i j h k) ∨ (∃x∈S.plank i j 0 1,p-embed x∈hull V) :=by
  by_cases ha:∃v:V,∃h k,S.Blank v i j h k
  · exact .inl ha
  right
  apply H.deal
  intro v h k M
  by_cases hk:S.Pos i j h k 1 0 0 1
  · by_cases hh:S.Pos i j h k 1 0 1 0
    · exact M.square_stamp H hh hk (by by_contra hy;exact ha ⟨v,h,k,M,hh,hk,hy⟩)
    obtain ⟨_,_,_,_,_,T⟩:=M.swap.contract_k (fun A=>hh A.swap)
    exact (T.contracted_stamp R ht H hn).swap
  obtain ⟨_,_,_,_,_,T⟩:=M.contract_k hk
  exact T.contracted_stamp R ht H hn

end Oda.Concrete.Smooth

