import P59

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

/-- The two possible facet types. Either the ordinary second basis
step is present or the triangle contributes the ray (1,c). -/
theorem split_sign {p q c d : ℤ}
    (neg : ∃ x y:ℤ, 0≤x ∧ 0≤y ∧ 0≤c*x+d*y ∧ x*p+y*q<0)
    (pos : ∃ x y:ℤ, 0≤x ∧ 0≤y ∧ 0≤c*x+d*y ∧ 0<x*p+y*q) :
    (p<0 ∧ 0<q ∧ (d= -1 → 0<p+c*q)) ∨ (0<p ∧ q<0 ∧ (d= -1 → p+c*q<0)) := by
  obtain ⟨x,y,hx,hy,he,hn⟩ := neg
  obtain ⟨u,v,hu,hv,hf,hp⟩ := pos
  rcases lt_or_ge p 0 with n|n
  · have g : 0<q := by
      by_contra! h
      linarith only [hp,mul_nonpos_of_nonneg_of_nonpos hu n.le,mul_nonpos_of_nonneg_of_nonpos hv h]
    refine .inl ⟨n,g,fun e=>?_⟩
    rw [e,neg_one_mul] at hf
    by_contra! h
    linarith only [hp,mul_nonneg hf g.le,mul_nonpos_of_nonneg_of_nonpos hu h]
  have g : q<0 := by
    by_contra! h
    linarith only [hn,mul_nonneg hx n,mul_nonneg hy h]
  have g' : 0<p := by
    by_contra! h
    linarith only [hp,mul_nonpos_of_nonneg_of_nonpos hu h,mul_nonpos_of_nonneg_of_nonpos hv g.le]
  refine .inr ⟨g',g,fun e=>?_⟩
  rw [e,neg_one_mul] at he
  by_contra! h
  linarith only [hn,mul_nonpos_of_nonneg_of_nonpos he g.le,mul_nonneg hx h]

theorem jump_index {p q c d h k l : ℤ}
    (hl : 0<l) (hh : l<h) (hd : -1≤d) (hk : 0≤d → 0<k)
    (hb : d= -1 → l<h+c*k) (dv : h*q-k*p ∣ l)
    (hp : p<0) (hq : 0<q) (hs : d= -1 → 0<p+c*q) : False := by
  have he : l<h*q-k*p := by
    rcases le_or_gt 0 k with e|e
    · linarith only [hh,le_mul_of_one_le_right (hl.trans hh).le (show 1≤q by omega),
        mul_nonpos_of_nonneg_of_nonpos e hp.le]
    have de : d= -1 := by
      by_contra hn
      exact (hk (by omega)).not_gt e
    linarith only [hb de,le_mul_of_one_le_right (hl.trans (hb de)).le (show 1≤q by omega),
      mul_neg_of_neg_of_pos e (hs de)]
  exact he.not_ge (Int.le_of_dvd hl dv)

end Ridge38

end Oda.Concrete.Smooth
