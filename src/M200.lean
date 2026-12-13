import M199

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

theorem scale (J:Glint p q n F) {g:Bool} (H:S.March z i g n t F x y) (l:ℝ):
    (a:ℝ)*(reachAt n t x y F l-F (X P.a)-l*(F (X Q.a)-F (X P.a)))=
      -F Q.e*dial P x y u l-F P.f*dial P x y w l:=by
  obtain ⟨e,f,g,K,Z⟩:=J.interpolate (t:=t) (H.e.trans_lt H.f)
  have h:=L.dial_formula A R H p l
  have j:=L.dial_formula A R H q l
  simp only [dial] at h j ⊢
  rw[Z,K,K,K,K,P.block.one,L.board.height,L.board.horiz.1,(left_end P).2,
    Int.cast_zero,Int.cast_add,Int.cast_one]
  linarith only [congrArg (e*·) h,congrArg (f*·) j]

theorem lower_tilt (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (M:S.RingChange z i (!ξ) m s (-F)) (hf:S.Loud i F) (H:S.March z i ξ n t F x y):
    F Q.e*dial P x y u 0 ≤ -F P.f*dial P x y w 0:=by
  have h:=H.dial_summit (X P.a) (A.hit P.a).fit.1 K
    (fun _ hx=>L.board.beyond A R K M hf hx) (r:=0) le_rfl zero_le_one
  linarith only [L.scale A R J H 0,mul_le_mul_of_nonneg_left h (Int.cast_nonneg L.ha.le : (0:ℝ)≤a)]

theorem upper_cross (J:Glint p q n F) (K:S.RingChange z i ξ n t F)
    (hf:S.Loud i F) (H:S.March z i ξ n t F x y) (h:F Q.f≤0):
    F Q.e *a+F Q.f*a≤ -F Q.e*dial P x y u 1-F P.f*dial P x y w 1:=by
  have he:F (X Q.d)≤F (X Q.b):=by
    rw[Q.d_eq,map_add,map_add,Pane.e,map_sub];linarith
  have hb:B Q.b=ξ:=by simpa using L.board.high.2.1
  have hd:B Q.d=ξ:=by simpa using L.board.high.2.2.2
  have e:=H.dial_summit (X Q.d) (A.hit Q.d).fit.1 K
    (fun _ hx=>A.tone_pair R Q.block.bd (hb.trans hd.symm) hf he (by rw[hd];exact hx))
    (r:=1) zero_le_one le_rfl
  rw[Q.d_eq,map_add,map_add] at e
  linarith only [L.scale A R J H 1,mul_le_mul_of_nonneg_left e (Int.cast_nonneg L.ha.le : (0:ℝ)≤a)]
end Lane

end Oda.Concrete.Smooth

