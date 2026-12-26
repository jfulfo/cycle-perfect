# GB: the folder with our Game Boy core (gb.c, gb.h, gbx.c, starts.h). It is already in this repository.
GB = ../tools/routes
CC = gcc
CXX = g++
CFLAGS = -O2 -march=native -Wall -Wextra -Wno-misleading-indentation -Wno-unused-parameter -I$(GB)
CXXFLAGS = -O2 -march=native -std=c++20 -Wall -Wno-misleading-indentation -I$(GB)
all: build/play build/lap build/probe build/verify build/starts build/mooneye build/sm83.so
build:
	mkdir -p build .tmp
build/gb.o: $(GB)/gb.c $(GB)/gb.h | build
	$(CC) $(CFLAGS) -c $< -o $@
build/play build/lap build/probe: build/%: loop/%.cpp loop/tet.h loop/logic.h loop/plan.h build/gb.o
	$(CXX) $(CXXFLAGS) $< build/gb.o -o $@
build/verify: loop/verify.c build/gb.o
	$(CC) $(CFLAGS) $^ -o $@
build/starts: starts.c $(GB)/gbx.c $(GB)/starts.h | build
	$(CC) -O2 -march=native -w -I$(GB) starts.c $(GB)/gbx.c -o $@ -pthread
build/mooneye: tests/mooneye.c build/gb.o
	$(CC) $(CFLAGS) $^ -o $@
build/sm83.so: tests/sm83.c $(GB)/gb.c $(GB)/gb.h | build
	$(CC) $(CFLAGS) -shared -fPIC tests/sm83.c $(GB)/gb.c -o $@
# The published loop was made before a correction of the interrupt timing in gb.c. This builds play and lap with the core of that hour.
build/as-used/gb.c: loop/core-as-used.patch $(GB)/gb.c $(GB)/gb.h | build
	mkdir -p build/as-used; cp $(GB)/gb.c $(GB)/gb.h build/as-used/; cd build/as-used && patch -p1 < ../../loop/core-as-used.patch
as-used: build/as-used/gb.c
	$(CC) -O2 -march=native -w -Ibuild/as-used -c build/as-used/gb.c -o build/as-used/gb.o
	for p in play lap; do $(CXX) -O2 -march=native -std=c++20 -w -Ibuild/as-used loop/$$p.cpp build/as-used/gb.o -o build/as-used/$$p || exit 1; done
.PHONY: all as-used
