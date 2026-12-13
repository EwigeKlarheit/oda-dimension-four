import K10

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T : S.Triangle v y₁ y₂ i j g h k 1 1 d')
include T

omit [Fintype I] in
theorem to_j (hp : S.Pos i g h k t r m n) : S.Pos i j h k t (1-t+m+d'*n-r) m n := by
  obtain ⟨x,hx,rfl,hr,rfl,rfl⟩ := hp
  rw [T.plane,one_mul] at hr
  exact ⟨x,hx,rfl,by omega,rfl,rfl⟩

theorem at_three (U : S.TriCap i j g h k l a b) (ha : 2≤a) : S.Pos i j h k 0 3 3 0 := by
  have hp := T.to_j (T.north.along_h T.north.switch.unit.switch U.east_step
    (show (0:ℤ)≤3 by omega) (by omega))
  simpa only [mul_zero, add_zero] using hp

theorem three (U : S.TriCap i j g h k l a b) (ha : 2≤a) (ht : 0≤t)
    (hs : 0≤s) (he : t+s=3) : S.Pos i j h k t s 3 0 :=
  T.base.on_sum ht hs he.symm (T.switch.at_three U.switch ha).switch (T.at_three U ha)

theorem top (U : S.TriCap i j g h k l a b) (hm : 0≤m) (hb : m≤1+b) :
    S.Pos i j h k 0 (1+m+d') m 1 := by
  have h₀ : S.Pos i g h k 0 0 0 1 := T.north.swap.diagonal.unit.diagonal.swap
  have hp := T.to_j (T.north.along_h h₀ U.side_step hm hb)
  simpa only [mul_one,sub_zero] using hp

theorem offaxis (U : S.TriCap i j g h k l a b) (hm : 0≤m) (hb : m≤1+b) (ht : 0≤t)
    (hs : 0≤s) (he : t+s=1+m+d') : S.Pos i j h k t s m 1 :=
  T.base.on_sum ht hs he.symm (T.switch.top U.switch hm hb).switch (T.top U hm hb)

omit [Fintype I] in
theorem cap_bound (U : S.TriCap i j g h k l a b) (hp : S.Pos i j h k t s m n)
    (he : t+s=3) : 0 ≤ 1-m+b*n+a*(m+d'*n-2) := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := hp
  have h₀ := (S.sl_iff _).mp hx l
  rw [U.wall,hh,hk,T.plane,hi,hj,hh,hk,one_mul,show 1-t-s+m+d'*n=m+d'*n-2 by omega] at h₀
  exact h₀

end Triangle

end Oda.Concrete.Smooth

