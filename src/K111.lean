import K110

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

theorem other (hb:3≤b) :
    ∃ u f, S.Lid k h u f ∧ b*f≤a+1 := by
  have hnc : ¬S.climb k (fun u=>u=h) := by
    rintro ⟨d,hd,hk,hh⟩
    have hf := P.side d
    rw [P.excess (by omega),hh _ rfl,mul_zero,zero_mul] at hf
    have := (S.sl_iff _).mp hd l;have := (S.sl_iff _).mp hd i
    have := mul_le_mul_of_nonneg_left hk (show 0≤b by omega);omega
  obtain ⟨x,hx,hi,hj,hh,hk,_⟩ := P.side_one
  obtain ⟨u,W,f,_,L⟩ := P.base.roll.switch.cap hnc hx hk hh (by omega) hx hk hh (by omega)
  obtain ⟨d,hd,hk,hh,hl,_⟩ := L.jump P.edge.roll.switch
  have hf := P.side d
  rw [hl,P.excess (by omega),hh,hk,mul_one,zero_mul,mul_add,mul_one] at hf
  have := (S.sl_iff _).mp hd i
  exact ⟨W,f,L,by omega⟩

theorem enough {W:I} {e:ℤ} (H:S.Lid h k W e) :
    ∃ t:ℤ,1≤t ∧ t≤e ∧ t≤3 ∧ b+1≤a*t := by
  have hp := H.positive P.near.high
  have ha := P.pos
  have hn := P.range
  by_cases hb : 3≤b
  · obtain ⟨u,f,L,hf⟩ := P.other hb
    have := le_mul_of_one_le_right (show 0≤b by omega) (L.positive P.near.high)
    by_cases he : e=1
    · have hh := H.cross L P.near.high
      rw [he] at hh
      have := mul_le_mul_of_nonneg_left (show 2≤f by omega) (show 0≤b by omega)
      exact ⟨1,by omega,by omega,by omega,by omega⟩
    exact ⟨2,by omega,by omega,by omega,by omega⟩
  have hh : b+1≤a*e := by
    have := H.cost P.near.high
    have hb' : b*S.D z k≤a*S.D z h := by
      have hbn : 2*b+n≤4 := by
        have := P.excess;by_cases h' : 2≤b
        · have := P.excess h';omega
        omega
      linarith only [P.depth,hbn]
    have hu := mul_le_mul_of_nonneg_left (H.cost P.near.high) (show 0≤a by omega)
    by_contra! hv
    have hg := mul_le_mul_of_nonneg_right (show a*e≤b by omega)
      (show 0≤S.D z k by have := P.near.high k;omega)
    linarith only [ha,hg,hu,hb']
  rcases le_total e 3 with he|he
  · exact ⟨e,hp,le_rfl,he,hh⟩
  exact ⟨3,by omega,he,le_rfl,by omega⟩

end Pier

end Oda.Concrete.Smooth

