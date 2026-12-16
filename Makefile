PAPERS := one-splitting-digit rank-two-periodicity logarithmic-growth linear-growth-132 fixed-game-exptime
LANGUAGES := en ja
FORMAL := one-splitting-digit logarithmic-growth logarithmic-growth/level-sets linear-growth-132 fixed-game-exptime

.PHONY: check formal papers
check:
	python3 -B verify.py

formal:
	@set -e; for dir in $(FORMAL); do \
		echo "Checking $$dir"; (cd "$$dir/formal" && python3 -B verify.py); \
	done

papers:
	@set -eu; for src in $(foreach lang,$(LANGUAGES),$(addsuffix /$(lang)/main.tex,$(PAPERS))); do \
		dir=$${src%/*}; out="$(CURDIR)/build/$$dir"; mkdir -p "$$out"; \
		case "$$dir" in */en) engine=pdflatex;; */ja) engine=lualatex;; *) echo "Unknown language in $$dir" >&2; exit 1;; esac; \
		echo "Building $$src"; \
		(cd "$$dir"; for pass in 1 2 3; do \
			"$$engine" -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$$out" "$${src##*/}" > "$$out/pass$$pass.txt" || { tail -40 "$$out/pass$$pass.txt"; exit 1; }; \
			if [ "$$pass" -ge 2 ] && ! grep -Eq "Rerun to get|Rerun to correct" "$$out/pass$$pass.txt"; then break; fi; \
		done); \
	done

.PHONY: dist
dist: check
	python3 -B package.py

.PHONY: formal-core
formal-core:
	cd logarithmic-growth/formal && python3 -B verify.py --core

.PHONY: check-extended
check-extended:
	python3 -B verify.py --extended
