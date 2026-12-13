import P110

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

namespace End
variable (C : End S i j h k v w y)
include C

omit [Fintype I] in
theorem swap : End S i h j k v w y :=
  ⟨C.board.rotate.swap,⟨C.zero.2.1,C.zero.1,C.zero.2.2⟩,
    ⟨C.one.2.1,C.one.1,C.one.2.2⟩⟩

theorem eval (R : L4 →+ ℤ) (hx : S.sl i x=S.sl i w) :
    R x-R w=S.sl j x*R (S.step v j)+
      S.sl h x*R (S.step v h)+S.sl k x*R (S.step v k) := by
  have u := C.board.loss R w
  have t := C.board.loss R x
  rw [C.zero.1,C.zero.2.1,C.zero.2.2] at u
  rw [hx] at t
  unfold speed at u t
  linear_combination u-t

theorem along (R : L4 →+ ℤ) (hy : S.sl i y=S.sl i w) :
    R (S.step v k)=R y-R w := by
  rw [C.eval R hy,C.one.1,C.one.2.1,C.one.2.2,zero_mul,zero_mul,one_mul,zero_add,zero_add]

variable (M : Rope (S.deck i t) H P Q w y)
include M

theorem neighbor (ht : t=0 ∨ t=1) :
    ∃ u:V, ∃ l n a b c, S.Shelter v u i j k h l n a b c ∧
      End S i j h l u y w ∧ n+a*t=1 := by
  obtain ⟨u,l,n,a,b,c,U⟩ := C.board.swap.shelter
  have l₀ : 1≤n+a*t := by
    have z := U.lower (t:=t) (s:=0) (r:=1) (f:=0)
      ⟨y,M.tip.1,M.tip.2,C.one.1,C.one.2.2,C.one.2.1⟩
    linarith only [z]
  have p₀ : S.Pos i j l h t 0 0 0 := by
    rcases ht with h|h
    · rw [h];exact U.top.at_corner
    rw [h];exact U.top.unit
  obtain ⟨x,hx,hi,hj,hk,hh⟩ := U.upper p₀
  simp only [mul_zero,add_zero] at hk
  have hh' (R : L4 →+ ℤ) : R x-R w=(n+a*t)*(R y-R w) := by
    rw [C.eval R (hi.trans M.base.2.symm),hj,hh,hk,C.along R (M.tip.2.trans M.base.2.symm),
      zero_mul,zero_mul,zero_add,zero_add]
  have h₁ := hh' H;rw [M.h] at h₁
  have h₂ := hh' Q;rw [M.q] at h₂
  have e : n+a*t=1 := by
    by_contra hn
    have hxy : H y<H x := by linarith only [h₁,M.h,l₀,show 1<n+a*t by omega]
    linarith only [h₂,M.q,(M.up x ⟨hx,hi⟩ hxy).2]
  refine ⟨u,l,n,a,b,c,U,⟨U.top.swap,⟨C.one.1,C.one.2.1,?_⟩,
    ⟨C.zero.1,C.zero.2.1,?_⟩⟩,e⟩
  · rw [U.eq,M.tip.2,C.one.1,C.one.2.1,C.one.2.2];linarith only [e]
  rw [U.eq,M.base.2,C.zero.1,C.zero.2.1,C.zero.2.2];linarith only [e]

end End
end Edge35

end Oda.Concrete.Smooth
