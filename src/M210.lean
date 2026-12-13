import M209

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

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}
namespace Lane
variable (L:S.Lane z i B P Q ξ p q a b c d u w)
include L
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
variable (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F)
    (C:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (e:0≤drift n x₀ x₁ (asTone u)+drift m y₀ y₁ (asTone u))
    (g:F Q.f≤0)
include J K M hf C e g

theorem lead : (b:ℝ)<dial Q y₀ y₁ w 1 ∧ 1<dial Q y₀ y₁ u 1:=by
  obtain ⟨i,j⟩:=L.chase A R J K M hf C e g
  exact ⟨(L.lift_bottom A R J K M hf C e g).trans i,
    (L.start A R J K M hf C e).trans_lt j⟩

theorem high_side : n y₁≤t ∧ b<w y₁-w (X P.a):=by
  have he:=(L.board.low_high _).mpr C.right.f
  have hl:= (L.lead A R J K M hf C e g).1
  have ht:= (L.both_drop A R J K M hf C e g).2
  have H:((1:ℝ)≤m y₁-(s:ℝ)):=by
    have hb: (s:ℝ)+1≤m y₁:=by exact_mod_cast C.right.f
    linarith
  have hy:=C.right.dial_high Q w
  rw[Int.cast_sub,Int.cast_sub,L.wg] at hy
  rw[dial_one] at hl
  have hw:(b:ℝ)<(w y₁-w (X P.a):ℝ):=by linarith only [hl,hy,mul_le_mul_of_nonneg_right H ht.le]
  exact ⟨he,by exact_mod_cast hw⟩

omit J K M hf e g in
theorem bottom_test (l:α) (e:B l= !ξ) :
    -(N l P.f:ℝ)*dial Q y₀ y₁ w 1-N l Q.e*dial Q y₀ y₁ u 1<
      (a:ℝ)*(N l (X l)-N l (X P.a):ℝ):=by
  have hh:reachAt m s y₀ y₁ (asTone (N l)) 1<N l (X l):=
    (C.right.between (asTone (N l)) zero_le_one le_rfl).2.trans_lt
      (max_lt (Int.cast_lt.mpr ((A.spear e).site _ C.right.lo.1))
        (Int.cast_lt.mpr ((A.spear e).site _ C.right.hi.1)))
  have f:=L.reflect.dial_formula A R C.right (N l) 1
  simp only[dial,Pane.swap,Pane.e,Pane.f] at f ⊢
  linarith only [f,mul_lt_mul_of_pos_left hh (Int.cast_pos.mpr L.ha : (0:ℝ)<a)]
end Lane

end Oda.Concrete.Smooth

