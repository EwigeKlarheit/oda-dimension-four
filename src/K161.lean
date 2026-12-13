import K160

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem Board.rise_at_fence {f:I} {e:ℤ} (M:S.Board v k i g h)
    (plane:∀x:L4, S.sl f x=1-(1+c)*S.sl h x-S.sl k x+e*S.sl g x) :
    ∃u:V,S.Board u f i g h := by
  have hf:S.level f v=1 := by
    change S.sl f v.val=1
    rw [plane,show S.sl h v.val=0 from M.k0, show S.sl k v.val=0 from M.i0,
      show S.sl g v.val=0 from M.h0];ring
  have ht:S.sl f (S.firstSite v k)=0 := by
    rw [plane,S.first_main M.i0,S.first_kept M.k0 M.ik.symm,S.first_kept M.h0 M.ih.symm];ring
  obtain ⟨u,N,_⟩ := M.adjacent hf ht
  exact ⟨u,N⟩

end Oda.Concrete.Smooth

