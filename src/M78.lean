import M77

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

namespace Rise

variable (H:Rise A U r)
include H

theorem continuous {f:ℝ→Tone} (hf:∀x,Continuous fun a:ℝ=>f a x):
    Continuous (fun a:ℝ=>H.slope (f a)):=by
  let b:=fun x y:L4=>fun a:ℝ=>(f a y-f a x)/(U x-U y)
  let g:=fun x:L4=>H.lo.sup' H.low (b x)
  have h:Continuous (H.hi.inf' H.high g):=Continuous.finset_inf' H.high
    fun x _=>Continuous.finset_sup' H.low fun y _=>((hf y).sub (hf x)).div_const _
  have he:(fun a:ℝ=>H.slope (f a))=H.hi.inf' H.high g:=by
    funext a
    simp only [slope,g,b,Finset.inf'_apply,Finset.sup'_apply]
  rwa [he]

theorem lower (h:∀x,Summit A (tip Q U l) x→ r < U x) : H.slope Q < l:=by
  obtain ⟨_,⟨y,hy,hb⟩⟩:=H.cross Q
  by_contra! hc
  have hf:=H.fin
  obtain ⟨x,hx₁,hx₂⟩:=Finset.exists_max_image hf.toFinset (tip Q U l)
    (hf.toFinset_nonempty.mpr ⟨y,hy.1⟩)
  have hx:Summit A (tip Q U l) x:=⟨hf.mem_toFinset.mp hx₁,fun a ha=>hx₂ _ (hf.mem_toFinset.mpr ha)⟩
  have ht:=h _ hx
  have h₁:=hy.2 _ hx.1
  have h₂:=hx.2 _ hy.1
  rw [tip_at,tip_at] at h₁ h₂
  have he:tip Q U l x=tip Q U l y:=by
    rw [tip_at,tip_at]
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (hb.trans ht.le))]
  exact hb.not_gt (h _ ⟨hy.1,fun a ha=>(hx.2 a ha).trans_eq he⟩)

end Rise

end Oda.Concrete.Smooth

