import K106

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Pier
variable (P:S.Pier z v w i j h k g l r n a b c d')
include P

omit [Fintype I] in
theorem side_barrier (hx:Site V 1 x) (hj:S.sl j x=0) (hh:S.sl h x=0)
    (hl:S.sl l x=1) (hk:2≤S.sl k x) : b=0 := by
  have he := P.side x
  rw [hj,hh,hl,mul_zero] at he
  have hp := P.range;have := (S.sl_iff _).mp hx i
  have := mul_le_mul_of_nonneg_left hk (show 0≤b by omega);omega

theorem no_lid {W:I} {e:ℤ} (L:S.Lid k l W e) : b=0 := by
  obtain ⟨x,hx,hk,hl,hh,hj⟩ := L.jump P.edge.roll.switch.rotate.swap
  have := L.positive P.near.high
  exact P.side_barrier hx hj hh hl (by omega)

theorem no_spring {W:I} {e:ℤ} (T:S.Triangle w y₁ y₂ h k W l j 1 e 0)
    (he:0<e) : b=0 := by
  obtain ⟨x,hx,hh,hk,hl,hj⟩ := T.north_unit
  exact P.side_barrier hx hj hh hl (by omega)

theorem mixed_case : S.Pos i j h k 2 1 1 1 ∨
    (a=1 ∧ b=0 ∧ ∃ (W:I) (e:ℤ), S.Spring h k W l e ∧ 2≤e) := by
  obtain ⟨x,hi,hj,hh,hk⟩ := P.base.site 2 1 1 1
  by_cases hx:Site V 1 x
  · exact .inl ⟨x,hx,hi,hj,hh,hk⟩
  obtain ⟨hl,hg⟩ := P.levels hi hj hh hk
  obtain ⟨y,hy,_,hyj,hyh,hyk,hyl⟩ := P.side_one
  have ht:∀ u,S.brim h k u → 0≤S.sl u x ∧ (S.sl u x=0→u=l) := by
    intro u hu
    have := P.major;have := P.rear;have := P.pos
    rcases P.rim hu with rfl|rfl|rfl|rfl <;> constructor <;> first | omega | exact fun _=>rfl
  obtain ⟨W,e,y₁,y₂,T,he⟩ := P.edge.roll.stop_pair P.near.high hh hk ht hx hy
    (by omega) hyl (by omega)
  have hb := P.no_spring T he
  have ha : a=1 := by
    by_contra! hn
    apply hx
    apply P.base.roll.pair_strict P.near.high hh hk
    intro u hu
    have := P.major;have := P.rear;have := P.pos
    rcases P.rim hu with rfl|rfl|rfl|rfl <;> omega
  refine .inr ⟨ha,hb,W,e,T.spring,?_⟩
  have he' := T.spring.cost P.near.high
  have hD := (P.zero hb).2
  rw [ha,one_mul] at hD
  have := P.near.high k
  by_contra! hn;rw [show e=1 by omega] at he';omega

end Pier

end Oda.Concrete.Smooth

