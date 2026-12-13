import K137

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r a 0 c d')
include B
theorem enough (A:S.Tight z i j h m x) (hh:S.sl h x=0) (hk:S.sl k x=1)
    (hd:1≤d') : ¬ S.climb k (fun e=>e=l ∨ e=h) := by
  rintro ⟨y,hy,hy₁,hy₂⟩
  obtain ⟨u,hi,hj,hu,hu'⟩ := B.base.site 1 2 0 2
  have hg : 0<S.sl g u := by rw [B.high,hi,hj,hu,hu',sub_self,mul_zero,mul_zero];omega
  have hl : S.sl l u=0 := by rw [B.side,hi,hu];ring
  have P:S.Pos i j h k 1 2 0 2 := by
    refine ⟨u,base_high (R:=fun e=>e=l) ⟨v,B.base.k0,B.base.h0⟩ hu' hu ?_
      ⟨y,hy,hy₁,?_⟩,hi,hj,hu,hu'⟩
    · intro e he
      rcases B.brim he.swap with rfl|rfl|rfl|rfl
      · exact ⟨by omega,by omega⟩
      · exact ⟨by omega,by omega⟩
      · exact ⟨by omega,by omega⟩
      exact ⟨hl.ge,fun _=>rfl⟩
    intro e he
    exact hy₂ _ (Or.symm he)
  have := (A.fixed P hh.ge).2;omega

omit [Fintype I] in
theorem inner_lid : S.Lid l h i a :=
  ⟨B.base.ih,fun d=>by rw [B.side];ring⟩
end Bend

end Oda.Concrete.Smooth

