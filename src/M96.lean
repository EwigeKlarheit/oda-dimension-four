import M95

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

namespace Board
variable (M:S.Board v i j h k)
include M

theorem skew_tubes (hp:p∈S.plank i j t m) (hp':p+f∈S.plank i j t m)
    (hq:q∈S.plank i j t m) (hq':q+g∈S.plank i j t m)
    (h₁:U f=0) (h₂:F g=0) (h₃:U g<0) (h₄:0<F f)
    (hu:U q<U p) (hv:F q<F p):
    BothTubes (S.plank i j t m) U F p q f g:=by
  rcases le_total ((U p-U q)*F f) ((F p-F q)*(-U g)) with h|h
  · left
    exact fun _ hz hz₁ hz₂=>M.pick_stride hp hp' hq hq' h₁ h₃.le hu h₄
      (by rwa[h₂,sub_zero]) hz hz₁ hz₂
  right
  have he:(-F) p<(-F) q:=by simpa using hv
  exact fun _ hz hz₁ hz₂=>M.pick_stride hq hq' hp hp' (by simp[h₂]) (show (-F) f≤0 from
    (neg_nonpos.mpr h₄.le)) he (show 0<(-U) g from neg_pos.mpr h₃)
    (by simp only [AddMonoidHom.neg_apply,h₁];linarith only [h]) hz hz₁ hz₂

theorem skew_iff (hp:p∈S.plank i j t m) (hp':p+f∈S.plank i j t m)
    (hq:q∈S.plank i j t m) (hq':q+g∈S.plank i j t m)
    (h₁:U f=0) (h₂:F g=0) (hu:U q<U p) (hv:F q<F p) (he:0<G f) (hh:0<G g):
    U g=0 ↔ F f=0:=by
  have hf:S.Walk i j f:=by simpa using plank_delta hp' hp
  have hg:S.Walk i j g:=by simpa using plank_delta hq' hq
  have h:=M.rank_two hf hg (plank_delta hp hq) U F G
  simp only [map_sub,h₁,h₂] at h
  constructor
  · intro ha;rw[ha] at h
    apply mul_left_cancel₀ (mul_pos (sub_pos.mpr hu) hh).ne'
    linarith only [h]
  intro ha;rw[ha] at h
  apply mul_left_cancel₀ (mul_pos (sub_pos.mpr hv) he).ne'
  linarith only [h]

end Board

end Oda.Concrete.Smooth

