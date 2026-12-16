# A lower bound from stacked triangulations

## Original statement

For every $\varepsilon>0$ and all sufficiently large $n$, any point set supporting every stacked triangulation of order $n$ has at least $(1.293-\varepsilon)n$ points.

## Source or original work

Scheucher, Schrezenmaier and Steiner prove a slightly stronger constant by counting labeled stacked triangulations.

## Definitions and assumptions

Start with a triangle and insert vertices in triangular faces, including the outer face, joining each new vertex to the three corners. Use distinct points of a fixed finite plane set for the vertices. Edges are segments meeting only at common endpoints and containing no extra vertices.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Smallest Universal Set of Points for Planar Graphs

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000045

File SHA-256: edc30dc36e83a6cfaa69260e249ca7a4b78769e4ff2eec25470df2d986c676bb

Problem 45, Partial results, stacked triangulations

This lower bound was improved to $1.235n$ (for sufficiently large~$n$) by
Kurowski \cite{k-lbnpd-04} and to $(1.293 - o(1))n$ by
Scheucher, Schrezenmaier, and Steiner \cite[Theorem~1]{sss-nupspg-20}
(even for stacked triangulations).
