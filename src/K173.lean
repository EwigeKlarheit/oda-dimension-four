import K172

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
variable (B:S.Bend v w i j h k g l r 1 (-1) c d')
include B
theorem no_triple (F:S.Final i j) (hc:c≤r) : False := by
  classical
  let U:Finset I:={i,k,l}
  obtain ⟨u,N,hu⟩:=B.north
  obtain ⟨u',N',_⟩:=B.bottom
  have M:=B.base
  have T:=B.top
  have hil:i≠l := by
    rintro rfl
    have := B.first;have := T.i0;omega
  have hjg:j≠g := by
    rintro rfl
    have := B.second;have := T.j0;omega
  have L:S.Collar h U := by
    constructor
    · simp [U,M.ih.symm,M.hk,T.ih.symm]
    intro x
    simp [U,M.ik,hil,T.ik.symm,B.side]
    ring
  have Z:Ends S h U v u j g :=
    ⟨M.h0,N.h0,extra_iff.mpr ⟨M.j0,M.jh,by simp [U,M.ij.symm,M.jk,N'.ij.symm]⟩,
      extra_iff.mpr ⟨N.j0,N.jh,by simp [U,N.ij.symm,N.jk,T.ij.symm]⟩,hjg⟩
  apply F.no_three M.jh L (by simp [U]) (by simp [U,M.ik,hil,T.ik.symm]) Z
  intro x hx
  have hi:=hx i (by simp [U]);have hk:=hx k (by simp [U]);have hl:=hx l (by simp [U])
  have hh:S.sl h x= -1 := by rw [B.side,hi,hk] at hl;omega
  rw [B.high,hi,hh,hk,sub_zero,mul_one,mul_neg_one,mul_zero]
  omega
end Bend

end Oda.Concrete.Smooth

