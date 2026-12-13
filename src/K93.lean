import K92

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Spring
variable (W:S.Spring i j g h c)
include W

theorem low (hh:S.sl h x=1) (hi:0≤S.sl i x) (hj:0≤S.sl j x) (hg:0≤S.sl g x)
    (ht:∀ r,S.brim i j r→0≤S.sl r x) : Site V 1 x := by
  apply low_criterion hh
  intro r ha
  rcases W.sides ha with rfl|rfl|rfl|he <;> first | assumption | exact ht _ he

theorem high {R:I→Prop} (hh:S.sl h x=2) (hi:0≤S.sl i x) (hj:0≤S.sl j x) (hg:0≤S.sl g x)
    (hi':S.sl i x=0→R i) (hj':S.sl j x=0→R j) (hg':S.sl g x=0→R g)
    (ht:∀ r,S.brim i j r→0≤S.sl r x ∧ (S.sl r x=0→R r)) (hr:S.climb h R) : Site V 1 x := by
  apply high_criterion hh hr
  intro r ha
  rcases W.sides ha with rfl|rfl|rfl|he
  · exact ⟨hi,hi'⟩
  · exact ⟨hj,hj'⟩
  · exact ⟨hg,hg'⟩
  exact ht _ he

end Spring

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k n c d')
include T

theorem brim {l:I} (he:S.brim h k l) : l=i ∨ l=j ∨ l=g := by
  by_contra! hn
  obtain ⟨hh,hk,u,hu,hv,hr⟩ := he
  have hp (x) (ha:S.sl h x=0) (hb:S.sl k x=0) :
      S.sl l x = S.level l v+S.speed v (S.row l) i*S.sl i x+
        S.speed v (S.row l) j*S.sl j x := by
    rw [T.base.row_sl l x,ha,hb,mul_zero,mul_zero,add_zero,add_zero]
  have hx := T.east.nonside hn.2.2 hn.2.1 hh hk
  have hy := T.north.nonside hn.1 hn.2.2 hh hk
  rw [hp _ T.east.h0 T.east.k0,show S.sl i y₁.val=n from T.on_i,
    show S.sl j y₁.val=0 from T.east.j0,mul_zero,add_zero] at hx
  rw [hp _ T.north.h0 T.north.k0,show S.sl j y₂.val=n from T.on_j,
    show S.sl i y₂.val=0 from T.north.i0,mul_zero,add_zero] at hy
  have he := T.plane u.val
  rw [show S.sl h u.val=0 from hu,show S.sl k u.val=0 from hv,mul_zero,mul_zero] at he
  have hg : 0≤S.sl g u.val := S.level_nonneg _ _
  have hpos : 0<S.sl l u.val := by
    rw [hp _ hu hv]
    apply quad_positive (X:=S.sl i u.val) (Y:=S.sl j u.val) (F:=n) (N:=n) (M:=-1) (S.level_nonneg _ _) _ (S.level_nonneg _ _)
      (by omega) (T.base.nonside hn.1 hn.2.1 hh hk) hx hy _
    · have : 0≤S.sl j u.val := S.level_nonneg _ _;omega
    rw [neg_one_mul,add_neg_cancel,mul_zero,add_zero];exact hx
  exact hpos.ne' hr

end Triangle

end Oda.Concrete.Smooth

