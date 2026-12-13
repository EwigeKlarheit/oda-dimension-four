import M125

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

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


def Toggles (U:Tone) (r:ℝ) (x y:L4):=¬(U x≤r ↔ U y≤r)

namespace Toggles
variable (H:Toggles U r x y)
include H

theorem symm : Toggles U r y x:=fun h=>H h.symm

theorem cases' : (U x≤r ∧ r<U y) ∨ (U y≤r ∧ r<U x):=by
  by_cases hx:U x≤r
  · exact .inl ⟨hx,lt_of_not_ge fun hy=>H (iff_of_true hx hy)⟩
  exact .inr ⟨le_of_not_gt fun hy=>H (iff_of_false hx hy.not_ge),lt_of_not_ge hx⟩

theorem opposed (O:Orders A U r F) (hx:x∈A) (hy:y∈A):
    0<(U y-U x)*(F y-F x):=by
  rcases H.cases' with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact mul_pos (sub_pos.mpr (ha.trans_lt hb)) (sub_pos.mpr (O y ⟨hy,hb⟩ x ⟨hx,ha⟩))
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (ha.trans_lt hb)) (sub_neg.mpr (O x ⟨hx,hb⟩ y ⟨hy,ha⟩))

theorem scale (O:Orders A U r F) (hx:x∈A) (hy:y∈A) (he:y=x+n • f):
    0<U f*F f:=by
  have ht:=H.opposed O hx hy
  rw[he,map_add,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,add_sub_cancel_left,
    add_sub_cancel_left] at ht
  by_contra! hh
  linarith only [ht,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (n:ℝ)) hh]

theorem spacing (he:y=x+e) (ha:U x≤r ↔ U (x+f)≤r) (hb:U y≤r ↔ U (y+f)≤r) :
    |U f| < |U e|:=by
  rw [map_add] at ha hb
  rcases H.cases' with ⟨hx,hy⟩|⟨hy,hx⟩
  · have hu:=ha.mp hx;have hv:=lt_of_not_ge (mt hb.mpr hy.not_ge)
    rw[he,map_add] at hv hy
    rw [abs_lt,abs_of_pos (show 0<U e by linarith only [hx,hy])]
    constructor <;>linarith only [hx,hy,hu,hv]
  have hu:=hb.mp hy;have hv:=lt_of_not_ge (mt ha.mpr hx.not_ge)
  rw[he,map_add] at hu hy
  rw [abs_lt,abs_of_neg (show U e<0 by linarith only [hx,hy])]
  constructor <;>linarith only [hx,hy,hu,hv]

end Toggles

end Oda.Concrete.Smooth

