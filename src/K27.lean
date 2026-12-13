import K26

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Gate
variable {e : ℤ} (G : S.Gate v y₁ w i j h k g l r m e a b c d')
include G

theorem long (hm : 2≤m) (hp : S.Pos i j h k 1 1 0 0) :
    S.FlatTop v y₁ i j h k g c d' ∨ S.Triangle v w y₁ i j g h k 2 c d' := by
  have ha := G.edge
  by_cases hr : r=0
  · rw [hr,zero_mul,add_zero] at ha
    exact .inl ⟨G.base,G.north,fun x => by rw [G.high,hr];ring,
      G.base.along_i hp ha (by omega) hm,hp⟩
  have h₀ := G.rate
  have h₁ := ha.nn.2.1
  have hr' : r=1 := by
    by_contra! h'
    nlinarith [show 2≤r by omega,mul_nonneg (show 0≤r-2 by omega) (show 0≤m-2 by omega)]
  rw [hr',one_mul] at h₁
  have hm' : m=2 := by omega
  have hn : S.level j y₁=2 := by
    have he := G.high y₁.val
    rw [show S.sl g y₁.val=0 from G.north.j0,show S.sl i y₁.val=0 from G.north.i0,
        show S.sl h y₁.val=0 from G.north.h0,show S.sl k y₁.val=0 from G.north.k0,
        hr',one_mul,mul_zero,mul_zero] at he
    change S.sl j y₁.val=2;omega
  have hg : g≠j := by intro e;rw [←e,G.north.j0] at hn;omega
  have hj : S.level j w=0 := by rw [G.reach_j,hr',hm'];norm_num
  refine .inr ⟨G.base,⟨G.top.j0,hj,G.top.h0,G.top.k0,hg,G.top.jh,G.top.jk,
    G.base.jh,G.base.jk,G.base.hk⟩,G.north,G.reach.trans hm',hn,?_⟩
  intro x;rw [G.high,hr'];ring

end Gate

end Oda.Concrete.Smooth

