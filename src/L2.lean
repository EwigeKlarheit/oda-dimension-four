import L1

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace PairRail
variable {P : Pad} {u s : ℤ} (C : S.PairRail z i j t r u s P)
include C

theorem integral : P.Integral (mirror z ∘ S.rail i j u s) := by
  refine ⟨fun _ hp X => C.top_witness hp X,?_⟩
  intro p hp a ha X
  rw [Function.comp_apply,mirror_r] at ha
  obtain ⟨_,_,_,M⟩ := C.N.chart
  obtain ⟨y,hy,he,hf⟩ := M.rail_side C.U (C.body.mp hp) (fun _ h => rail_bound h a)
    ha (-extend X.n)
  refine ⟨z-y,C.holds.mpr (by rwa [sub_sub_cancel]),?_,?_⟩
  · rw [Function.comp_apply,mirror_s,sub_sub_cancel];exact he
  rw [← X.at_int,map_sub]
  simp only [LinearMap.neg_apply,map_sub] at hf;unfold Row.r;rw [map_sub];linarith

theorem split {x : L4} (ha : P.holds (mirror z ∘ S.rail i j u s) x)
    (hb : P.holds (S.rail i j t r) x) : Split V z := by
  exact ⟨x,z-x,(C.N.holds.mp hb).1,(C.holds.mp ha).1,add_sub_cancel _ _⟩

end PairRail

end Oda.Concrete.Smooth

