import M118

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


theorem UnitGap.fan (H:UnitGap x y) (hy:y=x+n • f+a • e)
    (hn:0≤n) (ha:0≤a) (hd:0≤d) (he:a≤d*n)
    (hx:Summit A Q x) (hz:Summit A Q y) (hq:Q e≠0)
    (ht:∀u:ℤ,0≤u → u≤d → x+f+u • e∈A):
    ∃u:ℤ,0≤u ∧ u≤d ∧ y=x+f+u • e:=by
  have hv : Q x≤Q y:=hz.2 _ hx.1
  conv_rhs at hv => rw[hy,map_add,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  obtain ⟨u,hu,hu',he'⟩:∃u:ℤ,0≤u ∧ u≤d ∧ a=u*n:=by
    have hn':0≤(n:ℝ):=Int.cast_nonneg hn
    rcases lt_or_gt_of_ne hq with hq|hq
    · refine ⟨0,le_rfl,hd,?_⟩
      rw[zero_mul]
      have hh:=hx.2 _ (ht 0 le_rfl hd)
      rw[zero_smul,add_zero,map_add] at hh
      by_contra hh'
      linarith only [hv,mul_nonpos_of_nonneg_of_nonpos hn' (show Q f≤0 by linarith only[hh]),
        mul_neg_of_pos_of_neg (Int.cast_pos.mpr (ha.lt_of_ne (Ne.symm hh'))) hq]
    refine ⟨d,hd,le_rfl,?_⟩
    have hh:=hx.2 _ (ht d hd le_rfl)
    rw[map_add,map_add,map_zsmul,zsmul_eq_mul] at hh
    by_contra hh'
    have hl:(a:ℝ)<d*n:=by exact_mod_cast he.lt_of_ne hh'
    linarith only [hv,mul_nonpos_of_nonneg_of_nonpos hn' (show Q f+d*Q e≤0 by linarith only[hh]),
      mul_lt_mul_of_pos_right hl hq]
  rw [he',mul_comm u,mul_smul,add_assoc,←smul_add] at hy
  exact ⟨u,hu,hu',by rwa[H.along hy hn,one_smul,←add_assoc] at hy⟩

end Oda.Concrete.Smooth

