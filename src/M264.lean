import M263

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
namespace Road
variable (L:S.Road i B P Q ξ p q u w a 1 1 0)
include L

omit [Fintype I]
variable (A:S.Team z i B N T X) (H:S.March z i ξ n t F x y)
include A H
theorem rising (h:(a:ℝ)≤dial P x y q 1) : 0<drift n x y (asTone q):=by
  obtain ⟨u,_⟩:=L.strip A H.lo.1 H.e
  have e:(q x:ℝ)≤q (X P.a):=Int.cast_le.mpr u
  rw [dial_at] at h
  by_contra! hn
  linarith only [e,h,(Int.cast_pos.mpr L.pos : (0:ℝ)<a),
    mul_nonpos_of_nonneg_of_nonpos
      (show 0≤(t:ℝ)+1-n x by linarith only [(Int.cast_le.mpr H.e:(n x:ℝ)≤t)]) hn]

theorem inclined (h:(a:ℝ)≤dial P x y q 1) (e:drift n x y (asTone q)<a):
    (n+u) (X P.a)<(n+u) x:=by
  by_contra! hn
  have g:=(L.strip A H.lo.1 H.e).2 hn
  have g':(q x:ℝ)-q (X P.a)≤(a:ℝ)*(n x-t):=by exact_mod_cast g
  rw [dial_at] at h
  have he:0<(t:ℝ)+1-n x:=by linarith only [(Int.cast_le.mpr H.e:(n x:ℝ)≤t)]
  linarith only [g',h,mul_lt_mul_of_pos_left e he]

omit L A in
theorem tilting (h:dial P x y (n+u) 0<1) (e:(n+u) (X P.a)<(n+u) x):
    drift n x y (asTone (n+u))<0:=by
  have g:((n+u) (X P.a):ℝ)+1≤(n+u) x:=by exact_mod_cast (show (n+u) (X P.a)+1≤(n+u) x from e)
  rw [dial_at] at h
  by_contra! hn
  linarith only [g,h,mul_nonneg (sub_nonneg.mpr (Int.cast_le.mpr H.e : (n x:ℝ)≤t)) hn]

end Road

end Oda.Concrete.Smooth

