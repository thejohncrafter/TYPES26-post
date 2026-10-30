module TT.SyntacticLemmas.RewId where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (T : Typ Γ) → Data (Γ , T)

  info : GenericLemmaInfo Data
  info .lhs (mk T) = rew T T ⨟ end
  info .rhs (mk T) = end

  info .case-Γ-𝟙 Γ (mk T) =
    refl
  info .case-z-𝟙 Γ A (mk T) =
    refl
  info .case-s-𝟙 Γ A (mk T) v =
    refl
  info .case-s-te
               Γ (mk T) Δ A v te
               hrec-Δ hrec-A hrec-v =
    ≅-var⊎trm-inj₁ (≅-ctx-, hrec-Δ hrec-A)
                   (≅-var-s hrec-Δ hrec-A
                            (inj-var⊎trm-inj₁ hrec-Δ hrec-v))

  module Lemmas = MkGenericLemmas Data info

rew-id-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ tele te (rew T T) ]
  ≅ Δ
rew-id-ctx Δ T te = Lemmas.generic-lemma-ctx (mk T) Δ te

rew-id-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ tele te (rew T T) ]
  ≅ v
rew-id-var v T te =
  inj-var⊎trm-inj₁ (rew-id-ctx _ T te)
                   (Lemmas.generic-lemma-var (mk T) v te)

rew-id-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ tele te (rew T T) ]
  ≅ A
rew-id-typ A T te = Lemmas.generic-lemma-typ (mk T) A te

rew-id-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ tele te (rew T T) ]
  ≅ t
rew-id-trm t T te = Lemmas.generic-lemma-trm (mk T) t te

rew-id-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (T : Typ Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ tele te (rew T T) ]
  ≅ x
rew-id-var⊎trm x T te = Lemmas.generic-lemma-var⊎trm (mk T) x te
