import K20

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure FlatTop (S : Smooth V I) (v w : V) (i j h k g : I) (c d' : ℤ) : Prop where
  base : S.Board v i j h k
  north : S.Board w i g h k
  plane (x : L4) : S.sl g x=1-S.sl j x+c*S.sl h x+d'*S.sl k x
  edge : S.Pos i j h k 2 1 0 0
  mid : S.Pos i j h k 1 1 0 0

structure Bend (S : Smooth V I) (v w : V) (i j h k g l : I) (r a b c d' : ℤ) : Prop where
  base : S.Board v i j h k
  top : S.Board w l g h k
  rate : 0≤r
  high (x : L4) : S.sl g x=1+r*(1-S.sl i x)-S.sl j x+c*S.sl h x+d'*S.sl k x
  side (x : L4) : S.sl l x=1-S.sl i x+a*S.sl h x+b*S.sl k x

namespace FlatTop
variable (F : S.FlatTop v w i j h k g c d')
include F

omit [Fintype I] in
theorem swap : S.FlatTop v w i j k h g d' c :=
  ⟨F.base.swap,F.north.swap,fun x => by rw [F.plane];ring,F.edge.swap,F.mid.swap⟩

theorem one (hc : 1≤c) : S.Pos i j h k 1 2 1 0 := by
  have he : S.Pos i h g k 2 0 0 0 := by
    obtain ⟨x,hx,hi,hj,hh,hk⟩ := F.edge
    exact ⟨x,hx,hi,hh,by rw [F.plane,hj,hh,hk];ring,hk⟩
  obtain ⟨x,hx,hi,hh,hg,hk⟩ := F.north.rotate.swap.long_corner (by omega) he
  rw [F.plane,hh,hk,mul_one,mul_zero] at hg
  obtain ⟨m,hp,hm⟩ := F.base.lower_unit F.mid F.edge
  exact F.base.along_j hp ⟨x,hx,hi,rfl,hh,hk⟩ (by omega) (by omega)

omit [Fintype I] in
theorem depth (hz : S.Near z i j) : 4 ≤ c*S.D z h + d'*S.D z k := by
  have he := F.plane (z-0);simp only [sl_sub] at he
  linarith [hz.wj,hz.high g,F.plane 0]

omit [Fintype I] in
theorem lower (hp : S.Pos i j h k 1 2 m n) : 1≤c*m+d'*n := by
  obtain ⟨x,hx,_,hj,hh,hk⟩ := hp
  have := (S.sl_iff _).mp hx g
  rw [F.plane,hj,hh,hk] at this;omega

end FlatTop

end Oda.Concrete.Smooth

