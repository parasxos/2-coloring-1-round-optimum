FROM golang:1.26-bookworm AS landrun
RUN git clone --depth 1 https://github.com/Zouuup/landrun /src && cd /src && go build -o /landrun ./cmd/landrun

FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 xz-utils zstd && rm -rf /var/lib/apt/lists/*
COPY --from=landrun /landrun /usr/local/bin/landrun
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.34.1 --no-modify-path && lean --version
RUN git clone --depth 1 --branch v4.34.0 https://github.com/leanprover/lean4export /opt/lean4export && cd /opt/lean4export && echo "leanprover/lean4:v4.34.1" > lean-toolchain && lake build && cp .lake/build/bin/lean4export /usr/local/bin/lean4export
RUN git clone --depth 1 --branch v4.34.0 https://github.com/leanprover/comparator /opt/comparator && cd /opt/comparator && echo "leanprover/lean4:v4.34.1" > lean-toolchain && lake build && cp .lake/build/bin/comparator /usr/local/bin/comparator
RUN git config --global --add safe.directory '*'
WORKDIR /work/Formal
