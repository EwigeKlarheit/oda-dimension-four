import M165

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {F G W H:Tone}

theorem Stack.quadrant [Fintype α] (L:Stack B P Q c) (A:S.Team z i B N T X)
    (R:S.Outside z i) (hx:S.Zone z i c (embed x)) (h:t<n x)
    (u:G P.e≤0 ∧ G P.f≤0) (v:G Q.e≤0 ∧ G Q.f≤0) (e:G (X P.a)=G (X Q.a)):
    G (X P.a)≤G x:=by
  let k:=n x-t
  obtain ⟨r,l,y,w,E,hy,hw⟩:=L.round A R (k:=k) (by unfold k;omega) hx (by unfold k;omega)
  have hh:=congrArg G E.eq
  simp only [map_add,map_zsmul] at hh
  simp only [zsmul_eq_mul,Int.cast_sub,Int.cast_one] at hh
  have hr:0≤(r:ℝ):=Int.cast_nonneg E.one.1
  have hl:0≤(l:ℝ):=Int.cast_nonneg E.two.1
  have hk:0≤(k:ℝ):=Int.cast_nonneg E.size.le
  rw[←e] at hh
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hr u.1,mul_nonpos_of_nonneg_of_nonpos hl u.2,
    mul_nonneg hk (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hy) v.1),
    mul_nonneg hk (mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.mpr hw) v.2)]

theorem two_rows_interpolate {p₁ p₂ q₁ q₂ x y a b d f u v:ℝ}
    (hx:0<x)(hy:y≤0) (hp:p₁<0) (hr:p₂<0) (ha:0<a) (hb:0<b) (hd:0<d) (hf:0<f)
    (h₁:0≤a*p₁-b*q₁+u*x) (h₂:0≤a*p₂-b*q₂+u*y)
    (h₃:0≤d*p₁+f*q₁+v*x): d*p₂+f*q₂+v*y<0:=by
  have hn:y*p₁-x*p₂>0:=sub_pos.mpr
    ((mul_neg_of_pos_of_neg hx hr).trans_le (mul_nonneg_of_nonpos_of_nonpos hy hp.le))
  have hh:0<b*(y*q₁-x*q₂):=by
    linarith only [mul_pos ha hn,mul_nonneg hx.le h₂,mul_nonpos_of_nonpos_of_nonneg hy h₁]
  apply neg_of_mul_neg_right _ hx.le
  linarith only [mul_pos hd hn,mul_pos hf (pos_of_mul_pos_right hh hb.le),
    mul_nonpos_of_nonpos_of_nonneg hy h₃]

end Oda.Concrete.Smooth

