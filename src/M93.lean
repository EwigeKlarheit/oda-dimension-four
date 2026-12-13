import M92

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

def alignment (F:Tone) (p q z f:L4) (s:ℝ):ℝ:=
  ((1-s)*F p+s*F q-F z)/F f

namespace Board
variable (M:S.Board v i j h k)
include M

theorem align_aux (hp:S.Walk i j (p-z)) (hq:S.Walk i j (q-z)) (hf:S.Walk i j f)
    (ha:S.Walk i j a) (hu:U f=0) (ht:U a≠0)
    (hs:(1-s)*U p+s*U q=U z) (F G:Tone):
    ((1-s)*F p+s*F q-F z)*G f=((1-s)*G p+s*G q-G z)*F f:=by
  have h₁:=M.rank_two ha hp hf U F G
  have h₂:=M.rank_two ha hq hf U F G
  simp only [map_sub,hu] at h₁ h₂
  apply mul_left_cancel₀ ht
  linear_combination (1-s)*h₁+s*h₂+(F a*G f-F f*G a)*hs

theorem align (hp:p∈S.plank i j t m) (hq:q∈S.plank i j t m)
    (hz:z∈S.plank i j t m) (hf:S.Walk i j f)
    (ha:S.Walk i j a) (hu:U f=0) (ht:U a≠0) (he:0<F f)
    (hs:(1-s)*U p+s*U q=U z) (hl:0≤s) (hh:s≤1):
    Scope (S.plank i j t m) z f (alignment F p q z f s):=by
  intro G u h
  have hw:=M.align_aux (plank_delta hp hz) (plank_delta hq hz) hf ha hu ht hs F G
  rw[alignment,div_mul_eq_mul_div,hw,mul_div_cancel_right₀ _ he.ne']
  linarith only [mul_le_mul_of_nonneg_left (h _ hp) (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left (h _ hq) hl]
end Board

end Oda.Concrete.Smooth

