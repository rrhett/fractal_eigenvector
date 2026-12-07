all:	vietes_formula_addendum.pdf vietes_formula.pdf

vietes_formula_addendum.pdf:	vietes_formula_addendum.tex citations.bib
	pdflatex vietes_formula_addendum.tex
	biber vietes_formula_addendum
	pdflatex vietes_formula_addendum.tex
	pdflatex vietes_formula_addendum.tex

vietes_formula.pdf:	vietes_formula.tex citations.bib
	pdflatex vietes_formula.tex
	biber vietes_formula
	pdflatex vietes_formula.tex
	pdflatex vietes_formula.tex
