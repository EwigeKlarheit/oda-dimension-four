import K21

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
variable (B : S.Bend v w i j h k g l r a b c d')
include B

omit [Fintype I] in
theorem swap : S.Bend v w i j k h g l r b a d' c :=
  ⟨B.base.swap,B.top.swap,B.rate,fun x => by rw [B.high];ring,fun x => by rw [B.side];ring⟩

omit [Fintype I] in
theorem reverse (hr : r=0) : S.Bend v w j i h k l g 0 c d' a b :=
  ⟨B.base.switch,B.top.switch,le_rfl,fun x => by rw [B.side];ring,
    fun x => by rw [B.high,hr];ring⟩

omit [Fintype I] in
theorem first : S.level i w=1 := by
  have hu := B.side w.val
  rw [show S.sl l w.val=0 from B.top.i0,show S.sl h w.val=0 from B.top.h0,
      show S.sl k w.val=0 from B.top.k0,mul_zero,mul_zero] at hu
  change S.sl i w.val=1;omega

omit [Fintype I] in
theorem second : S.level j w=1 := by
  have hu := B.high w.val
  rw [show S.sl g w.val=0 from B.top.j0,show S.sl h w.val=0 from B.top.h0,
      show S.sl k w.val=0 from B.top.k0,show S.sl i w.val=1 from B.first,sub_self,
      mul_zero,mul_zero,mul_zero] at hu
  change S.sl j w.val=1;omega

omit [Fintype I] in
theorem depth (hz : S.Near z i j) : 4 ≤ a*S.D z h+b*S.D z k ∧ 4+r ≤ c*S.D z h+d'*S.D z k := by
  have he := B.high (z-0);have hf := B.side (z-0)
  simp only [sl_sub] at he hf
  rw [hz.wi,hz.wj] at he;rw [hz.wi] at hf
  constructor
  · linarith only [hf,hz.high l,B.side 0]
  linarith only [he,hz.high g,B.high 0]

omit [Fintype I] in
theorem lower (hp : S.Pos i j h k t s m n) :
    t-1≤a*m+b*n ∧ s-1+r*(t-1)≤c*m+d'*n := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := hp
  have he := (S.sl_iff _).mp hx l;have hf := (S.sl_iff _).mp hx g
  rw [B.side,hi,hh,hk] at he;rw [B.high,hi,hj,hh,hk] at hf
  exact ⟨by omega,by linarith⟩

end Bend

end Oda.Concrete.Smooth

