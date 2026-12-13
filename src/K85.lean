import K84

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

theorem quad_positive {A B C F N M X Y : ℤ}
    (hX : 0≤X) (hX' : X≤F) (hY : 0≤Y) (hY' : Y≤N+M*X)
    (h₁ : 0<A) (h₂ : 0<A+B*F) (h₃ : 0<A+C*N) (h₄ : 0<A+B*F+C*(N+M*F)) :
    0<A+B*X+C*Y := by
  have h (a b : ℤ) (ha : 0<a) (hb : 0<a+b*F) : 0 < a+b*X := by
    rcases le_total 0 b with e|e
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg e hX)
    linarith only [hb,mul_le_mul_of_nonpos_left hX' e]
  rcases le_total 0 C with e|e
  · exact add_pos_of_pos_of_nonneg (h _ _ h₁ h₂) (mul_nonneg e hY)
  have hh := h (A+C*N) (B+C*M) h₃ (by linarith only [h₄])
  linarith only [hh,mul_le_mul_of_nonpos_left hY' e]

theorem Board.nonside (M : S.Board v i j h k) (hi:g≠i) (hj:g≠j) (hh:g≠h) (hk:g≠k) :
    0<S.sl g v.val :=
  (S.level_nonneg _ _).lt_of_ne (Ne.symm (fun e => by
    rcases M.all_rows e with e|e|e|e <;> contradiction))

structure Quad (S : Smooth V I) (v v₁ v₂ v₃ : V) (i j h k g l : I) (L H m : ℤ) : Prop where
  base : S.Board v i j h k
  east : S.Board v₁ l j h k
  north : S.Board v₂ i g h k
  top : S.Board v₃ l g h k
  pos : 0<L
  width (x:L4) : S.sl h x=0 → S.sl k x=0 → S.sl l x=L-S.sl i x
  height (x:L4) : S.sl h x=0 → S.sl k x=0 → S.sl g x=H+m*S.sl i x-S.sl j x

end Oda.Concrete.Smooth

