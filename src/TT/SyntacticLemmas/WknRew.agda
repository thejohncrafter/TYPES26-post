module TT.SyntacticLemmas.WknRew where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (T₁ T₂ : Typ Γ) → Data Γ

  info : GenericLemmaInfo Data
  info .lhs (mk T₁ T₂) = wkn T₁ ⨟ rew T₁ T₂ ⨟ end
  info .rhs (mk T₁ T₂) = wkn T₂ ⨟ end

  info .case-Γ-𝟙 Γ (mk T₁ T₂) =
    refl
  info .case-z-𝟙 Γ A (mk T₁ T₂) =
    refl
  info .case-s-𝟙 Γ A (mk T₁ T₂) v =
    refl
  info .case-s-te
               Γ (mk T₁ T₂) Δ A v te
               hrec-Δ hrec-A hrec-v =
    ≅-var⊎trm-inj₁ (≅-ctx-, hrec-Δ hrec-A)
                   (≅-var-s hrec-Δ hrec-A
                            (inj-var⊎trm-inj₁ hrec-Δ hrec-v))

  module Lemmas = MkGenericLemmas Data info

wkn-rew-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ Δ [ tele te (wkn T₂) ]
wkn-rew-ctx Δ T₁ T₂ te = Lemmas.generic-lemma-ctx (mk T₁ T₂) Δ te

wkn-rew-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ v [ tele te (wkn T₂) ]
wkn-rew-var v T₁ T₂ te =
  inj-var⊎trm-inj₁ (wkn-rew-ctx _ T₁ T₂ te)
                   (Lemmas.generic-lemma-var (mk T₁ T₂) v te)

wkn-rew-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ A [ tele te (wkn T₂) ]
wkn-rew-typ A T₁ T₂ te = Lemmas.generic-lemma-typ (mk T₁ T₂) A te

wkn-rew-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ t [ tele te (wkn T₂) ]
wkn-rew-trm t T₁ T₂ te = Lemmas.generic-lemma-trm (mk T₁ T₂) t te

wkn-rew-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (T₁ T₂ : Typ Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T₁) ] [ tele (te [ wkn T₁ ]) (rew T₁ T₂) ]
  ≅ x [ tele te (wkn T₂) ]
wkn-rew-var⊎trm x T₁ T₂ te = Lemmas.generic-lemma-var⊎trm (mk T₁ T₂) x te
