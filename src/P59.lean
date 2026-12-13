import P58

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

namespace Drop
variable {u y' : V} {e r s : L4} (T : Drop S i j g h k v u y' w H c d)
include T
variable {a b : I} (M : Pit (S.deck i 1) H P Q w)
    (W : Turn (S.deck i 1) H P Q w F) (L : Shore S i j a b v w F)
    (U : S.Triad i H e r s P Q)

include W L
omit T in
theorem high (hy : y∈S.deck i 1) (hj : S.sl j y=0) (hn : y≠w) (M : Pit (S.deck i 1) H P Q w) :
    H w<H y := by
  have he := L.height W (.inr rfl) hy.2
  rw [hj,Int.cast_zero,zero_mul] at he
  exact W.high M hy (sub_eq_zero.mp he) hn

include M U
theorem tall {n:ℤ} (hp : S.Pos i j h k 1 0 1 n) (hn : c∣n) :
    S.row j r < H (S.step v h) + n*H (S.step v k) := by
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := T.tri.one_cost (t:=1) (s:=c) (by decide)
    (by have := T.big;omega) le_rfl
  obtain ⟨y,hy,yi,yj,yh,yk⟩ := hp
  have sx : x∈S.deck i 1 := ⟨hx,hi⟩
  have sy : y∈S.deck i 1 := ⟨hy,yi⟩
  have ex (R : L4 →+ ℤ) : count R w x = c*R (S.step v j)+R (S.step v h) := by
    rw [T.eval R sx,hj,hh,hk,one_mul,zero_mul,add_zero]
  have ey (R : L4 →+ ℤ) : count R w y = R (S.step v h)+n*R (S.step v k) := by
    rw [T.eval R sy,yj,yh,yk,one_mul,zero_mul,zero_add]
  have neg : H x<H w := sub_neg.mp (show count H w x<0 by rw [ex];exact T.neg)
  have pos : H w<H y := high W L sy yj (by rintro rfl;rw [T.zero.2.1] at yh;contradiction) M
  obtain ⟨ha,hb,_⟩ := M.cross _ sx neg _ sy pos
  have dv : c ∣ -det H Q w x y := by
    obtain ⟨m,em⟩ := hn
    unfold det
    rw [ex,ex,ey,ey,em]
    refine ⟨Q (S.step v h)*H (S.step v j)-H (S.step v h)*Q (S.step v j)
      +m*(Q (S.step v k)*(c*H (S.step v j)+H (S.step v h))-
        H (S.step v k)*(c*Q (S.step v j)+Q (S.step v h))),?_⟩
    ring
  have e₀ : c*count H w y =
      (-S.row j e)*det H P w x y + (S.row j r)*(-det H Q w x y) := by
    have f := L.row U (yi.trans T.wi.symm)
    rw [yj] at f
    have g := L.row U (hi.trans T.wi.symm)
    rw [hj] at g
    unfold det
    linear_combination count H w y * g - count H w x * f
  obtain ⟨h₁,h₂⟩ := L.slopes W (.inr rfl) U
  rw [←ey]
  by_contra! le
  linarith only [e₀,mul_pos h₁ ha,
    mul_le_mul_of_nonneg_left le (show 0≤c by have := T.big;omega),
    mul_le_mul_of_nonneg_left (Int.le_of_dvd (neg_pos.mpr hb) dv) h₂.le]

end Drop

end Ridge38

end Oda.Concrete.Smooth
