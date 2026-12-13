import K195

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem all_bare (I:Type*) [Fintype I] : Bare I := by
  apply bare_of_final
  · intro V S i j z hz F v h k M m x A
    exact M.all_old hz F A
  intro V S i j z hz F v h k M
  exact M.all_inserted hz

theorem all_pinned (I:Type*) [Fintype I] : Pinned I :=
  pinned_of_bare all_bare I

theorem third_split (hd:∀ i,3≤S.D z i) (he:∃ i,S.D z i=3) : Split V z := by
  by_contra H
  rcases (residual hd he H).2 with L|⟨i,j,hi,hj,hne,_,hm⟩
  · exact H (label_split hd L)
  exact H ((all_pinned I V S z i j ⟨hi,hj,hd⟩ (fun e=>hne (congrArg S.row e)) hm).split)

theorem layer_three (S:Smooth V I) : S.layer 3 :=
  fun _ _ hd he=>third_split hd he

theorem idp_iff_mixed (S:Smooth V I) : IDP V ↔ ∀ i,(S.facet i).chart.mixed := by
  rw [S.idp_iff_two]
  exact ⟨fun he=>he.1,fun he=>⟨he,S.layer_three⟩⟩

end Oda.Concrete.Smooth

