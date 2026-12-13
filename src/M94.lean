import M93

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

theorem align_width {a b c:ℝ} (ha:0<a) (hb:0≤b) (hc:0≤c) (he:0<F f)
    (h:(F p-F q)*b≥a*(F f-F g)):
    alignment F p q z f (c/a)+1≤alignment F (p+f) (q+g) z f (c/(a+b)):=by
  have hh:=add_pos_of_pos_of_nonneg ha hb
  rw[alignment,alignment,map_add,map_add]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hc]

theorem chord_interpolate {a c:ℝ} (ha:0<a) (hp:U p-U q=a) (hz:U p-U z=c) :
    (1-c/a)*U p+(c/a)*U q=U z:=by
  field_simp
  linear_combination -c*hp+a*hz

namespace Board
variable (M:S.Board v i j h k)
include M

theorem pick_stride (hp:p∈S.plank i j t m) (hp':p+f∈S.plank i j t m)
    (hq:q∈S.plank i j t m) (hq':q+g∈S.plank i j t m)
    (hu:U f=0) (hv:U g≤0) (h₀:U q<U p) (he:0<F f)
    (h₁:(F p-F q)*(-U g)≥(U p-U q)*(F f-F g))
    (hz:z∈S.plank i j t m) (h₂:U q≤U z) (h₃:U z≤U p):
    Stride (S.plank i j t m) z f:=by
  have hf:S.Walk i j f:=by simpa only [add_sub_cancel_left] using plank_delta hp' hp
  have ht:U (p-q)≠0:=by rw [map_sub];exact (sub_pos.mpr h₀).ne'
  have ha:=sub_pos.mpr h₀
  have hb:=neg_nonneg.mpr hv
  have hc:=sub_nonneg.mpr h₃
  have hh:=add_pos_of_pos_of_nonneg ha hb
  refine ⟨_,_,align_width (z:=z) ha hb hc he h₁,?_,?_⟩
  · exact M.align hp hq hz hf (plank_delta hp hq) hu ht he
      (chord_interpolate ha rfl rfl) (div_nonneg hc ha.le) ((div_le_one ha).mpr (by linarith))
  exact M.align hp' hq' hz hf (plank_delta hp hq) hu ht he
    (chord_interpolate hh (by rw [map_add,map_add,hu];ring) (by rw [map_add,hu,add_zero]))
    (div_nonneg hc hh.le) ((div_le_one hh).mpr (by linarith))

end Board

end Oda.Concrete.Smooth

