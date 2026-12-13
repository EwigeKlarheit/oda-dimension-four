import M168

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

theorem neg_factor_left {x y z:ℤ}(h:z*y ≤ z*x) (hz:z<0):x≤y:=by
  by_contra! hn;exact h.not_gt (mul_lt_mul_of_neg_left hn hz)
theorem neg_factor_right {x y z:ℤ}(h:y*z ≤ x*z) (hz:z<0):x≤y:=by
  by_contra! hn;exact h.not_gt (mul_lt_mul_of_neg_right hn hz)

def Direct (P:Pane X n t) (p q:L4→+ℤ):Prop:=p P.e*q P.f<p P.f*q P.e

theorem Direct.ne (O:Direct P p q):p P.e*q P.f≠p P.f*q P.e:=ne_of_lt O

theorem Stack.interlock [Fintype α] (L:Stack B P Q false) (A:S.Team z i B N T X)
    (R:S.Outside z i) (hp:S.Spear z i false X P.a p) (hq:S.Spear z i true X Q.a q)
    (U:Direct P p q)(W:Direct Q p q):
    0<q P.f ∧ 0<p Q.e ∧ p P.f*q Q.e<p Q.e*q P.f:=by
  obtain ⟨a,b⟩:=hp.negative
  obtain ⟨d,f⟩:=hq.negative
  have h {d f:ℤ}:=L.no_scale A R hp hq U.ne (d:=d) (f:=f)
  unfold Direct at U W
  have cross: p P.f*q Q.e<p Q.e*q P.f:=by
    by_contra! hi
    by_cases hs:0<q P.f
    · exact h hs (neg_pos.mpr b) (by linarith only [U]) (by linarith only)
        (by linarith only [hi]) (by
          have v:p Q.f*q P.f≤q Q.f*p P.f:=by
            apply neg_factor_left _ d
            linarith only [mul_le_mul_of_nonneg_left W.le hs.le,
              mul_le_mul_of_nonpos_left hi f.le]
          linarith only [v])
    by_cases ht:0<p Q.e
    · exact h (neg_pos.mpr d) ht (by
        have v:q P.e*p Q.e≤p P.e*q Q.e:=by
          apply neg_factor_left _ b
          linarith only [mul_le_mul_of_nonneg_left U.le ht.le,
            mul_le_mul_of_nonpos_left hi a.le]
        linarith only [v]) (by linarith only [hi]) (by linarith only) (by linarith only [W])
    have ht₁:q P.e≤0:=neg_factor_left
      (by rw[mul_zero];exact (mul_nonneg_of_nonpos_of_nonpos a.le (not_lt.mp hs)).trans U.le) b
    have ht₂:p Q.f≤0:=neg_factor_right
      (by rw[zero_mul];exact (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp ht) f.le).trans W.le) d
    exact h (d:=1) (f:=1) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  have pos : 0<p Q.e*q P.f:=(mul_pos_of_neg_of_neg b d).trans cross
  rcases (mul_pos_iff.mp pos) with v|v
  · exact ⟨v.2,v.1,cross⟩
  have ht₁:q P.e≤0:=neg_factor_left
      (by rw[mul_zero];exact (mul_nonneg_of_nonpos_of_nonpos a.le v.2.le).trans U.le) b
  have ht₂:p Q.f≤0:=neg_factor_right
      (by rw[zero_mul];exact (mul_nonneg_of_nonpos_of_nonpos v.1.le f.le).trans W.le) d
  exact False.elim (h (d:=1) (f:=1) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega))

end Oda.Concrete.Smooth

