import M43

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

def Fits (X:α→L4) (P:Fin 4→α) (i j:Fin 4) :=
  Pair X P i j ∧ ∀a,num X P (X a) i+num X P (X a) j=0 ∨
    num X P (X a) i+num X P (X a) j=vol X P

def Ear (X:α→L4) (P:Fin 4→α) (i j:Fin 4) :=
  ∃a, num X P (X a) i=0 ∧ num X P (X a) j= -vol X P

theorem exhaust {D a b c d:ℤ} (p:0<D)
    (ha:|a|≤D) (hb:|b|≤D) (hc:|c|≤D) (hd:|d|≤D) (hm:a+b+c+d=D)
    (hdv:D∣a+b) (hh: (a+b≠0) ∧ (a+b≠D))
    (hw: D∣a ∨ D∣b ∨ D∣c ∨ D∣d → D∣a ∧ D∣b ∧ D∣c ∧ D∣d) :
    (a=0 ∧ b= -D) ∨ (b=0 ∧ a= -D) ∨ (c=0 ∧ d= -D) ∨ (d=0 ∧ c= -D):=by
  rw [abs_le] at ha hb hc hd
  have hm' : a+b<0∨D<a+b:=by
    by_contra! he
    have :=Int.le_of_dvd (show 0<a+b by omega) hdv;omega
  have : D∣a∧D∣b∧D∣c∧D∣d:=by
    apply hw
    cases hm' with
    | inl h=>have :=Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hdv)
             right;right;left;rw [show c=D by omega]
    | inr h=>have :=Int.le_of_dvd (sub_pos.mpr h) (dvd_sub hdv (dvd_refl D))
             left;rw [show a=D by omega]
  have aux(k:ℤ)(hk:D∣k) : k=0∨k≤ -D∨D≤k:=by
    rcases lt_trichotomy k 0 with e|e|e
    · have :=Int.le_of_dvd (neg_pos.mpr e) (dvd_neg.mpr hk);omega
    · exact .inl e
    · exact .inr (.inr (Int.le_of_dvd e hk))
  obtain ⟨a₁,b₁,c₁,d₁⟩:=this
  rcases hm' with e|e
  · have :=aux a a₁;have :=aux b b₁; omega
  right;right
  have :=aux c c₁;have :=aux d d₁;omega

end Oda.Concrete.White

