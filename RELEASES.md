# Version 1.0.0

Five English manuscripts and independent Lean projects on Poisson processes and stationary renewal processes. The manuscripts are dated 1 January 2027. Each includes an AI assistance statement and has a separate BibTeX entry in the [paper index](papers/README.md).

The renewal manuscript studies the reflection question posed by Spinka. [Exact.lean](reflection/Lean/Exact.lean) gives equivariance on all inputs. The maps are inverse almost surely. [PoissonCountPGF.lean](reflection/Lean/PoissonCountPGF.lean) identifies the output by the joint probability generating functions of counts in disjoint bounded Borel sets. Other projects address source-independent coding, finite splitting, group actions and equivariant thinning.

The snapshot includes 5 PDFs, 60 TeX source files and 1,329 Lean files. The checks use Lean 4.37.1, mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf and the additional dependency pinned in the thinning project. No project build products or dependency caches are included. Consult the [build instructions](README.md#reproduce-a-check) and the proof index in each project. The [paper index](papers/README.md) links each PDF to its TeX sources and Lean project. In the renewal project compile paper.tex with pdfLaTeX until references settle.

The manuscripts and TeX sources use CC BY 4.0. The Lean proofs and verification code use Apache 2.0. See [licensing and third-party notices](LICENSE.md).
